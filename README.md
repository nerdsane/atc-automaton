# Sydney Air Traffic Control (SYD) — Temper Automaton

Live Sydney terminal airspace control built as a cognitive application on **Temper**, running on public ADS-B flight data.

- **Live standalone app:** https://a85m08yh6p79.unikon.app/
- **Research demo only:** reads public ADS-B traffic around Sydney (SYD); no aircraft receives instructions.

## Architecture

The entire application is one verified automaton defined in [`temper/app.qnt`](temper/app.qnt) with nine Verus-proved Rust WASM modules in [`temper/modules/`](temper/modules/) and a React radar surface in [`ui/`](ui/).

- **Shared representation:** One `Sector` record holds the live radar picture (`planes`, `flights`, crossing runways `34L` and `07/25`, and active clearances), alongside `Clearance`, `Instruction`, `Agent`, `Session`, `Turn`, and `ToolCall` records.
- **System 0 (Deterministic safety kernel):**
  - Sweeps live public ADS-B traffic around Sydney every 15 s (`temper/modules/feed.rs`).
  - Checks every proposed 4D flight vector 300 s ahead at 21 steps (`temper/modules/sepcheck.rs`): 5 nm lateral or 1,000 ft vertical separation from both live traffic and other active clearances, plus Sydney's locked 3,000 ft minimum safe altitude floor and 90 s radar-picture freshness bound.
  - Enforces single-slot crossing runway exclusion (`34L` × `07/25`), role boundaries, 120 s wake spacing, night curfew, and emergency preemption (`7700` / `7600` / `7500`).
- **System 1 (Triage):** Every 60 s, `temper/modules/jev.rs` classifies the live sector as `quiet`, `watch`, or `escalate` (failing safe to `escalate` on low confidence or timeout).
- **System 2 (Four controller agents):** Only on `escalate` (or an explicit `wake_agents` call), Jev's triage transition directly wakes four concurrent LLM controller agent sessions — **Approach (`APP`)**, **Tower (`TWR`)**, **Departure (`DEP`)**, and **Emergency (`EMG`)** — via `temper/modules/turn_runner.rs` and `temper/modules/unikon_door.rs`.
- **Configurable autonomy (Cedar):** Controller agents can inspect live state and propose moves; they cannot approve their own clearances, skip separation checks, or act outside their role.

## Formal Verification

Before Temper launches the application, the kernel verifies four layers:

1. **State-machine invariants (`temper/app.qnt`):** All **27/27** safety invariants (crossing-runway exclusion, separation and 3,000 ft altitude floor on every active clearance, approved-only pilot read-back, airborne handoff floor, emergency squawk authenticity, curfew, wake spacing, monotonic counters) are inductively proved across every reachable state.
2. **Rust WASM logic (`temper/modules/`):** All **9/9** Rust modules — including `sepcheck.rs` (4D separation and 3,000 ft floor arithmetic), `feed.rs`, `jev.rs`, and the agent/door modules — are proved with **Verus**.
3. **Independent Lean 4 proof checking (`proofs/lean4/`):**
   - [`proofs/lean4/SydneyAtcRules.lean`](proofs/lean4/SydneyAtcRules.lean): all **27/27** Quint state-machine rules independently checked by stock Lean 4.34.0 (339 obligations, zero `sorry`, standard axioms only).
   - [`proofs/lean4/SepcheckCert.lean`](proofs/lean4/SepcheckCert.lean): all **299/299** Verus verification conditions for `sepcheck.rs` independently checked by stock Lean 4.34.0 (zero `sorry`, standard axioms only).
4. **Deterministic simulation testing:** Tested across crash restarts, mid-commit faults, network partitions, torn writes, and disk-full faults with zero safety violations.

## Repository Layout

```text
temper/
  app.qnt                 # Complete Quint specification, 27 invariants, and Cedar policies
  modules/
    sepcheck.rs           # Verus-proved 4D separation & 3,000 ft floor checker
    feed.rs               # Live public ADS-B sweep parser
    jev.rs                # System 1 triage classifier
    turn_runner.rs        # LLM agent loop
    unikon_door.rs        # Authenticated MCP door for controller agents
    door_auth.rs          # Agent request signing middleware
    door_sign.rs          # Signed door request helper
    bearer.rs             # Token verification helper
    computer_door.rs      # Sandbox tool execution door
ui/
  main.tsx                # Live Sydney radar scope, System 0 command deck, Agents (4) view
  app.css                 # Monochrome Grisaille styling
proofs/lean4/
  SydneyAtcRules.lean     # Stock Lean 4 certificate for all 27/27 Quint safety rules
  SepcheckCert.lean       # Stock Lean 4 certificate for all 299/299 sepcheck.rs VCs
```
