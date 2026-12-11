import { useEffect, useMemo, useRef, useState } from "react";
import { start, useRecords, move } from "@katagami/app";
import "./app.css";

const U = 3_600_000;

type Plane = { x: number; y: number; alt: number; vx: number; vy: number; rate: number; squawk: number; gs: number; trk: number };
type Cleared = { x: number; y: number; alt60: number; vx: number; vy: number; rate: number; target60: number; has_target: boolean; t0: number; until: number; role: string };

function entries<T>(v: unknown): [string, T][] {
  let d: unknown = v;
  if (typeof d === "string") {
    try { d = JSON.parse(d); } catch { return []; }
  }
  if (Array.isArray(d)) {
    return d
      .map((e) => (Array.isArray(e) ? [String(e[0]), e[1] as T] : e && typeof e === "object" && "key" in e ? [String((e as any).key), (e as any).value as T] : null))
      .filter(Boolean) as [string, T][];
  }
  if (d && typeof d === "object") return Object.entries(d as Record<string, T>);
  return [];
}

const PLANE_PATH = "M0,-9.5 L1.6,-2.2 L9.0,1.6 L9.0,3.4 L1.6,1.5 L1.4,6.0 L4.2,7.6 L4.2,9.1 L0,7.7 L-4.2,9.1 L-4.2,7.6 L-1.4,6.0 L-1.6,1.5 L-9.0,3.4 L-9.0,1.6 L-1.6,-2.2 Z";
const PHASES = ["Unassigned", "Approaching", "Handed to TWR", "On 34L", "On 07", "Handed to DEP", "Departing"];
const ORDER_NAMES: Record<number, string> = {
  1: "4D vector",
  2: "Track arrival",
  3: "Hand to TWR",
  4: "Clear runway",
  5: "Vacate runway",
  6: "Accept DEP",
  7: "Complete",
  8: "Declare EMER",
  9: "Resolve EMER",
  10: "Register DEP",
  11: "Drop track",
};

function toMs(v: unknown): number {
  if (typeof v === "number") return Number.isFinite(v) ? v : 0;
  if (typeof v === "string") {
    const n = Number(v);
    if (Number.isFinite(n) && n > 0) return n;
    const t = Date.parse(v);
    return Number.isFinite(t) ? t : 0;
  }
  return 0;
}

function recTimeMs(r: any): number {
  return toMs(r?.created_at ?? r?.moved_at ?? r?.last_event_at ?? r?.updated_at ?? 0);
}

function relAge(tsMs: number, nowMs: number): string {
  if (!tsMs) return "";
  const s = Math.max(0, Math.floor((nowMs - tsMs) / 1000));
  if (s < 60) return `${s}s ago`;
  const m = Math.floor(s / 60);
  if (m < 60) return `${m}m ago`;
  return `${Math.floor(m / 60)}h ago`;
}


function LiveAtcApp() {
  const interactive = true;
  const [refreshTick, setRefreshTick] = useState<number>(0);
  const [pendingVerdict, setPendingVerdict] = useState<{ label: string; cs: string; sinceMs: number } | null>(null);
  const rawSectors = useRecords("sector", { limit: 5 + (refreshTick % 40) }) as any[];
  const rawClearances = useRecords("clearance", { limit: 50 + (refreshTick % 40) }) as any[];
  const rawInstructions = useRecords("instruction", { limit: 50 + (refreshTick % 40) }) as any[];
  const rawSessions = useRecords("session", { limit: 12 + (refreshTick % 20) }) as any[];
  const lastSecRef = useRef<any[]>([]);
  const lastClrRef = useRef<any[]>([]);
  const lastInstRef = useRef<any[]>([]);
  const lastSessRef = useRef<any[]>([]);
  if (rawSectors?.length) lastSecRef.current = rawSectors;
  if (rawClearances?.length) lastClrRef.current = rawClearances;
  if (rawInstructions?.length) lastInstRef.current = rawInstructions;
  if (rawSessions?.length) lastSessRef.current = rawSessions;
  const sectors = rawSectors?.length ? rawSectors : lastSecRef.current;
  const clearances = rawClearances?.length ? rawClearances : lastClrRef.current;
  const instructions = rawInstructions?.length ? rawInstructions : lastInstRef.current;
  const sessions = rawSessions?.length ? rawSessions : lastSessRef.current;
  const sector = sectors?.[0];
  const f = sector?.fields ?? {};

  const wiredAgents = useMemo(() => {
    const specs = [
      { role: "APP", name: "Approach", agentId: "app-controller", sessionId: String(f.app_session || "") },
      { role: "TWR", name: "Tower", agentId: "twr-controller", sessionId: String(f.twr_session || "") },
      { role: "DEP", name: "Departure", agentId: "dep-controller", sessionId: String(f.dep_session || "") },
      { role: "EMG", name: "Emergency", agentId: "flow-controller", sessionId: String(f.flow_session || "") },
    ];
    return specs.map((sp) => {
      const rec =
        (sp.sessionId ? sessions.find((x: any) => x.id === sp.sessionId) : null) ||
        sessions.find((x: any) => String(x?.fields?.agent || "") === sp.agentId);
      const sf = rec?.fields || {};
      const place = String(rec?.place || "idle");
      const active = ["thinking", "connecting", "calling", "acting", "starting", "compacting"].includes(place);
      return {
        ...sp,
        id: rec?.id || sp.agentId,
        place,
        active,
        turns: Number(sf.turns || 0),
        tokens: Number(sf.tokens_in || 0) + Number(sf.tokens_out || 0),
        reply: String(sf.reply || sf.why || ""),
        ts: rec ? toMs(rec.moved_at || rec.updated_at || rec.last_event_at || rec.created_at) : 0,
      };
    });
  }, [sessions, f.app_session, f.twr_session, f.dep_session, f.flow_session]);
  const activeAgentCount = wiredAgents.filter((a) => a.active).length;

  const planes = useMemo(() => entries<Plane>(f.planes), [f.planes]);
  const active = useMemo(() => entries<Cleared>(f.active), [f.active]);
  const flights = useMemo(() => Object.fromEntries(entries<number>(f.flights).map(([k, v]) => [k, Number(v) || 0])), [f.flights]);

  const [zoom, setZoom] = useState<number>(45);
  const [speed, setSpeed] = useState<number>(10);
  const [feedTab, setFeedTab] = useState<"all" | "agents" | "clearances" | "instructions">("all");
  const [picked, setPicked] = useState<string>("");
  const [selectedFeed, setSelectedFeed] = useState<{ id: string; cs: string; hdg: number; alt: number; label: string } | null>(null);
  const [statusMsg, setStatusMsg] = useState<string>("");
  const [busyAct, setBusyAct] = useState<string>("");
  const [nowMs, setNowMs] = useState<number>(() => Date.now());

  useEffect(() => {
    if (!interactive) return;
    let raf = 0;
    let last = 0;
    const tick = (t: number) => {
      if (t - last >= 33) {
        last = t;
        setNowMs(Date.now());
      }
      raf = requestAnimationFrame(tick);
    };
    raf = requestAnimationFrame(tick);
    return () => cancelAnimationFrame(raf);
  }, [interactive]);

  const pictureAtMs = toMs(f.picture_at);
  const rawAgeS = pictureAtMs ? Math.max(0, (nowMs - pictureAtMs) / 1000) : 0;
  const elapsedS = rawAgeS <= 20 ? rawAgeS * speed : 20 * speed + Math.min(160, rawAgeS - 20);
  const ageDisp = Math.floor(rawAgeS);
  const nextInS = pictureAtMs ? Math.max(0, Math.ceil(15 - (rawAgeS % 15))) : 15;
  // One full 360 deg sweep per 15 s ADS-B cycle
  const sweepDeg = ((nowMs / 1000) * 24) % 360;

  const steepestDescending = useMemo(() => {
    const desc = planes.filter(([, p]) => p.rate <= -400 && p.alt > 3000 && p.alt < 12000);
    desc.sort((a, b) => (a[1].alt + a[1].rate * 5) - (b[1].alt + b[1].rate * 5));
    return desc[0] || planes.find(([, p]) => p.rate < 0) || planes[0];
  }, [planes]);

  const targetCs = picked || steepestDescending?.[0] || "";
  const targetPlane = planes.find(([cs]) => cs === targetCs)?.[1];
  const targetPhase = PHASES[flights[targetCs] ?? 0] || "Unassigned";
  const stop = (e: any) => e.stopPropagation();

  useEffect(() => {
    if (!interactive) return;
    const ms = !sector ? 2500 : activeAgentCount > 0 ? 3000 : 15000;
    const t = window.setInterval(() => {
      if (!document.hidden) setRefreshTick((n) => n + 1);
    }, ms);
    return () => window.clearInterval(t);
  }, [interactive, !!sector, activeAgentCount > 0]);

  const runProbe = async (label: string, fn: () => Promise<any>) => {
    if (!sector || !interactive) return;
    const startedMs = Date.now() - 3000;
    const cs = targetCs;
    setBusyAct(label);
    setPendingVerdict({ label, cs, sinceMs: startedMs });
    setStatusMsg(`${label}: checking with Temper System 0…`);
    try {
      const r = await fn();
      if (r?.ok) {
        setStatusMsg(`${label}: checked by Temper System 0 — loading verdict…`);
        window.setTimeout(() => setRefreshTick((n) => n + 1), 300);
        window.setTimeout(() => setRefreshTick((n) => n + 1), 1600);
        window.setTimeout(() => setRefreshTick((n) => n + 1), 3400);
      } else {
        setPendingVerdict(null);
        setStatusMsg(`${label}: ${r?.reason || "refused — checked by Temper System 0"}`);
      }
    } catch (err: any) {
      setPendingVerdict(null);
      setStatusMsg(`${label}: ${err?.message || "error"}`);
    } finally {
      setBusyAct("");
    }
  };

  const half = 200;
  const k = half / zoom;
  const at = (x: number, y: number) => [half + (x / U) * k, half - (y / U) * k];
  const rwPx = (bearing: number, halfPx: number) => {
    const r = (bearing * Math.PI) / 180;
    const dx = Math.sin(r) * halfPx;
    const dy = -Math.cos(r) * halfPx;
    return { x1: half - dx, y1: half - dy, x2: half + dx, y2: half + dy };
  };
  const r34 = rwPx(335, 30);
  const r07 = rwPx(65, 22);

  const holder = String(f.holder || "");
  const rwyNum = Number(f.runway || 0);
  const locked = rwyNum === 34 || rwyNum === 7;
  const stroke34 = rwyNum === 34 ? "#ffffff" : rwyNum === 7 ? "#4d4d4d" : "#8a8a8a";
  const stroke07 = rwyNum === 7 ? "#ffffff" : rwyNum === 34 ? "#4d4d4d" : "#8a8a8a";
  const rwyLabel = rwyNum === 34 ? `34L · ${holder || "held"}` : rwyNum === 7 ? `07/25 · ${holder || "held"}` : "Both clear";
  const s1VerdictRaw = String(f.s1_verdict || "watching");
  const s1Verdict = s1VerdictRaw.charAt(0).toUpperCase() + s1VerdictRaw.slice(1);
  const s1Conf = Math.round(Number(f.s1_lead || 0) / 10);
  const rawS2Note = String(f.s2_note || "");
  const s2Note = activeAgentCount > 0 ? `${activeAgentCount} controller agent${activeAgentCount === 1 ? "" : "s"} running live turns…` : s1VerdictRaw === "escalate" && rawS2Note.startsWith("System 1 does not escalate")
    ? "System 1 escalated — controllers dispatching next cycle."
    : rawS2Note || `${Number(f.handoffs || 0)} handoffs · ${Number(f.instructions || 0)} instructions`;

  const feedItems = useMemo(() => {
    const clrs = (clearances || []).map((c: any) => {
      const cf = c.fields || {};
      const ok = String(c.place || "").toLowerCase() === "approved";
      const cs = String(cf.callsign || "");
      return {
        id: `c-${c.id}`,
        kind: "clearance" as const,
        cs,
        hdg: Number(cf.hdg ?? -1),
        alt: Number(cf.alt ?? -1),
        ts: recTimeMs(c),
        tag: "System 0",
        title: `${cs || "—"} · ${cf.role === "FLOW" ? "EMG" : (cf.role || "APP")} · alt ${Number(cf.alt) === -1 ? "keep" : `${cf.alt} ft`}`,
        badge: ok ? "Approved" : `Refused (${cf.min_alt_ft} ft)`,
        ok,
        why: String(cf.why || ""),
      };
    });
    const insts = (instructions || []).map((n: any) => {
      const nf = n.fields || {};
      const ok = String(n.place || "").toLowerCase() === "done";
      const actName = ORDER_NAMES[Number(nf.order)] || `Order ${nf.order}`;
      const cs = String(nf.callsign || "");
      return {
        id: `i-${n.id}`,
        kind: "instruction" as const,
        cs,
        hdg: -1,
        alt: -1,
        ts: recTimeMs(n),
        tag: String(nf.role === "FLOW" ? "EMG" : (nf.role || "S2")),
        title: `${cs || "—"} · ${actName}${Number(nf.runway) ? ` (${nf.runway === 34 ? "34L" : "07"})` : ""}`,
        badge: ok ? "Done" : "Declined",
        ok,
        why: String(nf.why || ""),
      };
    });
    const pool = feedTab === "clearances" ? clrs : feedTab === "instructions" ? insts : [...clrs, ...insts];
    pool.sort((a, b) => b.ts - a.ts);
    return pool.slice(0, 5);
  }, [clearances, instructions, feedTab]);

  useEffect(() => {
    if (!pendingVerdict) return;
    const match = feedItems.find((it) => it.ts >= pendingVerdict.sinceMs && (!pendingVerdict.cs || it.cs === pendingVerdict.cs));
    if (match) {
      setStatusMsg(`${pendingVerdict.label} → ${match.badge}: ${match.why}`);
      setPendingVerdict(null);
    }
  }, [feedItems, pendingVerdict]);

  // Projected 300 s vector overlay when a clearance/instruction row is selected in the feed
  const selectedProjection = useMemo(() => {
    if (!selectedFeed?.cs) return null;
    const p = planes.find(([n]) => n === selectedFeed.cs)?.[1];
    const c = active.find(([n]) => n === selectedFeed.cs)?.[1];
    if (!p && !c) return null;
    const bx0 = p ? p.x + p.vx * elapsedS : c!.x;
    const by0 = p ? p.y + p.vy * elapsedS : c!.y;
    let vx = c ? c.vx : p!.vx;
    let vy = c ? c.vy : p!.vy;
    if (!c && selectedFeed.hdg >= 0 && p) {
      const spdU = Math.hypot(p.vx, p.vy) || (Math.max(120, Number(p.gs || 180000) / 1000) * U) / 3600;
      const rad = (selectedFeed.hdg * Math.PI) / 180;
      vx = Math.sin(rad) * spdU;
      vy = Math.cos(rad) * spdU;
    }
    const [ax, ay] = at(bx0, by0);
    const [bx, by] = at(bx0 + vx * 300, by0 + vy * 300);
    return { cs: selectedFeed.cs, ax, ay, bx, by, label: selectedFeed.label };
  }, [selectedFeed, planes, active, elapsedS, zoom]);

  const liveAlt = targetPlane ? Math.max(0, Math.round(targetPlane.alt + (targetPlane.rate / 60) * elapsedS)) : 0;

  return (
    <div className="atc-canvas atc-canvas-live" onClick={stop}>
      <div className="atc-head">
        <h1 className="atc-title" style={{ fontSize: 24, margin: 0 }}>Sydney ATC (SYD) · Live on Temper</h1>
        <div className="atc-live-clock">
          <span className="atc-live-dot-ink atc-live-pulse" />
          <span className="atc-mono">{sector ? `Sweep #${Number(f.sweeps || 0)} · ${ageDisp}s ago · next in ${nextInS}s` : "Connecting to live Sydney sector…"}</span>
        </div>
      </div>

      <div className="atc-cols-live">
        <div className="atc-radar-box">
          <div className="atc-radar-top">
            <span><span className="atc-live-dot atc-live-pulse" />Sydney terminal · {zoom} NM · {speed}× motion</span>
            <span>{planes.length} aircraft · {active.length} cleared</span>
          </div>
          <svg className="atc-radar-svg" viewBox="0 0 400 400" role="img" aria-label="Live Sydney ADS-B radar">
            <defs>
              <clipPath id="atcScopeClip"><circle cx={half} cy={half} r={194} /></clipPath>
              <linearGradient id="atcSweepGrad" x1="0%" y1="0%" x2="100%" y2="0%">
                <stop offset="0%" stopColor="#ffffff" stopOpacity="0" />
                <stop offset="100%" stopColor="#ffffff" stopOpacity="0.22" />
              </linearGradient>
            </defs>
            <circle cx={half} cy={half} r={194} fill="#141414" stroke="#363636" strokeWidth="1" />
            {[64, 129, 194].map((r, idx) => (
              <g key={r}>
                <circle cx={half} cy={half} r={r} fill="none" stroke="#2c2c2c" strokeWidth="0.8" strokeDasharray={idx === 2 ? undefined : "2 4"} />
                <text x={half + 5} y={half - r + 11} fill="#666666" fontSize="8" fontFamily="Deck Roboto Mono, monospace">
                  {Math.round(((idx + 1) / 3) * zoom)}nm
                </text>
              </g>
            ))}
            <line x1={half} y1={6} x2={half} y2={394} stroke="#242424" strokeWidth="0.7" />
            <line x1={6} y1={half} x2={394} y2={half} stroke="#242424" strokeWidth="0.7" />

            {/* Live rotating monochrome radar sweep wedge (360 deg per 15 s) */}
            <g transform={`rotate(${sweepDeg.toFixed(2)} ${half} ${half})`} clipPath="url(#atcScopeClip)" style={{ pointerEvents: "none" }}>
              <path d={`M${half},${half} L${half},${half - 194} A194,194 0 0,1 ${half + 107},${half - 162} Z`} fill="url(#atcSweepGrad)" />
              <line x1={half} y1={half} x2={half + 107} y2={half - 162} stroke="#ffffff" strokeOpacity="0.52" strokeWidth="1.2" />
            </g>

            {/* Crossing runways 34L/16R and 07/25 with dashed centerlines & lock ring */}
            <g>
              <line {...r34} stroke={stroke34} strokeWidth={rwyNum === 34 ? 5.5 : 4.2} />
              <line {...r07} stroke={stroke07} strokeWidth={rwyNum === 7 ? 5.5 : 4.2} />
              <line {...r34} stroke="#141414" strokeWidth="0.8" strokeDasharray="4 4" />
              <line {...r07} stroke="#141414" strokeWidth="0.8" strokeDasharray="4 4" />
              <circle
                cx={half}
                cy={half}
                r={locked ? 5.5 : 3}
                fill={locked ? "#141414" : "#d6d6d6"}
                stroke={locked ? "#ffffff" : "none"}
                strokeWidth="1.8"
              />
              <g fill="#9e9e9e" fontSize="8" fontFamily="Deck Roboto Mono, monospace">
                <text x={r34.x1 + 4} y={r34.y1 + 9} fontWeight="700">34L</text>
                <text x={r34.x2 - 18} y={r34.y2 - 3}>16R</text>
                <text x={r07.x1 - 14} y={r07.y1 + 8} fontWeight="700">07</text>
                <text x={r07.x2 + 3} y={r07.y2 - 2} fontWeight="700">25</text>
              </g>
            </g>

            {/* Active 300 s clearance vectors */}
            <g clipPath="url(#atcScopeClip)">
              {active.map(([cs, c]) => {
                const p = planes.find(([n]) => n === cs)?.[1];
                const bx0 = p ? p.x + p.vx * elapsedS : c.x;
                const by0 = p ? p.y + p.vy * elapsedS : c.y;
                const [ax, ay] = at(bx0, by0);
                const [bx, by] = at(bx0 + c.vx * 300, by0 + c.vy * 300);
                return (
                  <g key={`c-${cs}`}>
                    <line x1={ax} y1={ay} x2={bx} y2={by} stroke="#ffffff" strokeWidth="1.2" strokeDasharray="4 3" opacity="0.72" />
                    <circle cx={bx} cy={by} r={2.2} fill="#ffffff" />
                  </g>
                );
              })}

              {/* Highlighted 300 s projection when user clicks a feed clearance */}
              {selectedProjection && (
                <g>
                  <line
                    x1={selectedProjection.ax}
                    y1={selectedProjection.ay}
                    x2={selectedProjection.bx}
                    y2={selectedProjection.by}
                    stroke="#ffffff"
                    strokeWidth="2"
                    strokeDasharray="5 3"
                  />
                  <circle cx={selectedProjection.bx} cy={selectedProjection.by} r={3.5} fill="#ffffff" stroke="#141414" strokeWidth="1" />
                  <text
                    x={Math.min(340, Math.max(24, selectedProjection.bx + 6))}
                    y={Math.min(380, Math.max(22, selectedProjection.by - 4))}
                    fill="#ffffff"
                    fontSize="8"
                    fontFamily="Deck Roboto Mono, monospace"
                    fontWeight="700"
                  >
                    +300s · {selectedProjection.cs}
                  </text>
                </g>
              )}
            </g>

            {/* Real airplane silhouettes rotated to heading */}
            <g clipPath="url(#atcScopeClip)">
              {[...planes]
                .sort((a, b) => Number(a[0] === targetCs) - Number(b[0] === targetCs))
                .map(([cs, p]) => {
                  const px = p.x + p.vx * elapsedS;
                  const py = p.y + p.vy * elapsedS;
                  const [x, y] = at(px, py);
                  if (x < 8 || x > 392 || y < 8 || y > 392) return null;
                  const pAlt = Math.max(0, Math.round(p.alt + (p.rate / 60) * elapsedS));
                  const gsKt = Math.round(Number(p.gs || 0) / 1000);
                  const isSel = cs === targetCs;
                  const isDesc = p.rate <= -400 && pAlt < 11000;
                  const color = isSel ? "#ffffff" : isDesc ? "#ededed" : "#b8b8b8";
                  const trail = gsKt > 20 ? Math.min(20, Math.max(7, gsKt / 22)) : 0;
                  const leader = gsKt > 20 ? Math.min(18, Math.max(6, gsKt / 26)) : 0;
                  return (
                    <g
                      key={cs}
                      className="atc-plane-blip"
                      data-cs={cs}
                      data-x={x.toFixed(2)}
                      data-y={y.toFixed(2)}
                      style={{ cursor: "pointer" }}
                      onClick={(e) => { e.stopPropagation(); setPicked(cs); setSelectedFeed(null); }}
                    >
                      <circle cx={x} cy={y} r={14} fill="transparent" />
                      {isSel && (
                        <circle
                          cx={x}
                          cy={y}
                          r={14}
                          fill="rgba(255,255,255,0.12)"
                          stroke="#ffffff"
                          strokeWidth="1.2"
                          strokeDasharray="3 2"
                        />
                      )}
                      <g transform={`translate(${x.toFixed(2)}, ${y.toFixed(2)}) rotate(${Number(p.trk || 0)})`}>
                        {trail > 0 && (
                          <line x1="0" y1="8" x2="0" y2={8 + trail} stroke={color} strokeWidth={isSel ? 1.4 : 0.9} strokeOpacity={isSel ? 0.5 : 0.22} />
                        )}
                        {leader > 0 && (
                          <line x1="0" y1="-9" x2="0" y2={-(9 + leader)} stroke={color} strokeWidth={isSel ? 1.3 : 0.85} strokeOpacity={isSel ? 0.8 : 0.35} strokeDasharray="2 2" />
                        )}
                        <path d={PLANE_PATH} transform={`scale(${isSel ? 1.2 : 0.85})`} fill={color} stroke="#141414" strokeWidth="0.6" />
                      </g>
                      <text x={x + 9} y={y - 2} fill={color} fontSize="8.5" fontFamily="Deck Roboto Mono, monospace" fontWeight={isSel ? "700" : "500"}>
                        {cs}
                      </text>
                      <text x={x + 9} y={y + 7} fill="#8a8a8a" fontSize="7.5" fontFamily="Deck Roboto Mono, monospace">
                        {Math.round(pAlt / 100).toString().padStart(3, "0")}{p.rate < -200 ? "↓" : p.rate > 200 ? "↑" : "="}
                      </text>
                    </g>
                  );
                })}
            </g>
            {planes.length === 0 && (
              <text x={half} y={half + 40} textAnchor="middle" fill="#a3a3a3" fontSize="11" fontFamily="Deck Roboto Mono, monospace">
                {sector ? "Waiting for 15 s Sydney ADS-B sweep…" : "Connecting to live Sydney ADS-B…"}
              </text>
            )}
          </svg>
          <div className="atc-radar-bar">
            <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
              <div className="atc-zoom-group" role="group" aria-label="Radar range">
                {[25, 45, 80].map((z) => (
                  <button
                    key={z}
                    type="button"
                    className={`atc-zoom-btn ${zoom === z ? "atc-zoom-active" : ""}`}
                    onClick={(e) => { e.stopPropagation(); setZoom(z); }}
                  >
                    {z} nm
                  </button>
                ))}
              </div>
              <div className="atc-zoom-group" role="group" aria-label="Motion speed">
                {[1, 5, 10].map((s) => (
                  <button
                    key={s}
                    type="button"
                    className={`atc-zoom-btn ${speed === s ? "atc-zoom-active" : ""}`}
                    onClick={(e) => { e.stopPropagation(); setSpeed(s); }}
                  >
                    {s}×
                  </button>
                ))}
              </div>
            </div>
            <span className="atc-mono atc-radar-sel">
              {targetCs ? `${targetCs} · ${liveAlt.toLocaleString()} ft · ${Math.round(Number(targetPlane?.gs || 0) / 1000)} kt` : "Click aircraft"}
            </span>
          </div>
        </div>

        <div className="atc-tower-col">
          {/* System 1 / System 2 / System 0 Live Status Strip */}
          <div className="atc-sys-strip">
            <div className="atc-sys-box">
              <div className="atc-sys-top">
                <span className="atc-sys-lbl">S1 · Triage</span>
                <span className="atc-tag atc-tag-ink">{s1Verdict}{s1Conf ? ` · ${s1Conf}%` : ""}</span>
              </div>
              <div className="atc-sys-meta">{Number(f.triages || 0)} triages · {planes.length} in scope</div>
            </div>

            <div className="atc-sys-box" style={{ cursor: "pointer" }} onClick={() => setFeedTab("agents")}>
              <div className="atc-sys-top">
                <span className="atc-sys-lbl">S2 · 4 agents</span>
                <span className={`atc-tag ${activeAgentCount > 0 ? "atc-tag-ink" : ""}`}>
                  {activeAgentCount > 0 ? `${activeAgentCount} active` : `${wiredAgents.reduce((a, b) => a + b.turns, 0)} turns`}
                </span>
              </div>
              <div className="atc-sys-meta atc-ellipsis" title={s2Note}>
                {s2Note}
              </div>
            </div>

            <div className="atc-sys-box">
              <div className="atc-sys-top">
                <span className="atc-sys-lbl">S0 · Runways</span>
                <span className="atc-tag" style={{ whiteSpace: "nowrap" }}>{rwyLabel}</span>
              </div>
              <div className="atc-sys-meta">{Number(f.approved || 0)} approved · {Number(f.refused || 0)} refused</div>
            </div>
          </div>

          {/* Interactive Controller Command Deck */}
          <div className="atc-cmd-card">
            <div className="atc-cmd-head">
              <span className="atc-mono" style={{ fontSize: 12, fontWeight: 700, color: "#111111" }}>
                {targetCs || "None"}{targetPlane ? ` · ${liveAlt.toLocaleString()} ft · ${targetPlane.rate} fpm` : ""}
              </span>
              <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                <span className="atc-tag">{targetPhase}</span>
                <span className="atc-mono" style={{ fontSize: 10.5, color: "#6b6b6b" }}>Click radar blip</span>
              </div>
            </div>
            <div className="atc-actions">
              <button
                type="button"
                className="atc-btn atc-btn-ink"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Track arrival", () => move("sector", sector.id, "instruct", { order: 2, callsign: targetCs, agent_role: "APP", runway: 0 }))}
              >
                Track (APP)
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Hand to TWR", () => move("sector", sector.id, "instruct", { order: 3, callsign: targetCs, agent_role: "APP", runway: 0 }))}
              >
                Hand to TWR
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Clear Runway 34L", () => move("sector", sector.id, "instruct", { order: 4, callsign: targetCs, agent_role: "TWR", runway: 34 }))}
              >
                Clear Runway 34L
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Clear Runway 07", () => move("sector", sector.id, "instruct", { order: 4, callsign: targetCs, agent_role: "TWR", runway: 7 }))}
              >
                Clear Runway 07
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={(!holder && !targetCs) || !!busyAct}
                onClick={() => runProbe("Vacate", () => move("sector", sector.id, "instruct", { order: 5, callsign: holder || targetCs, agent_role: "TWR", runway: 0 }))}
              >
                Vacate
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Turn only (keep descent)", () => move("sector", sector.id, "request_vector", { callsign: targetCs, agent_role: "APP", alt: -1, hdg: 70, spd: -1 }))}
              >
                Turn only (keep descent)
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!targetCs || !!busyAct}
                onClick={() => runProbe("Descend to 2,000 ft", () => move("sector", sector.id, "request_vector", { callsign: targetCs, agent_role: "APP", alt: 2000, hdg: -1, spd: -1 }))}
              >
                Descend to 2,000 ft
              </button>
              <button
                type="button"
                className="atc-btn"
                disabled={!sector || !!busyAct || activeAgentCount > 0}
                onClick={() => {
                  setFeedTab("agents");
                  runProbe("Wake 4 agents", () => move("sector", sector.id, "wake_agents", {}));
                }}
              >
                {activeAgentCount > 0 ? `Agents running (${activeAgentCount})` : "Wake 4 agents"}
              </button>
            </div>
            {statusMsg && <div className="atc-mono atc-ellipsis" style={{ fontSize: 11, color: "#4a4a4a" }}>{statusMsg}</div>}
          </div>

          {/* Live Streaming Feed (Newest First) */}
          <div className="atc-feed-list">
            <div className="atc-feed-bar">
              <span className="atc-section-label">Live stream (newest first)</span>
              <div className="atc-tab-group" role="tablist">
                {(["all", "agents", "clearances", "instructions"] as const).map((tab) => (
                  <button
                    key={tab}
                    type="button"
                    role="tab"
                    aria-selected={feedTab === tab}
                    className={`atc-tab-btn ${feedTab === tab ? "atc-tab-active" : ""}`}
                    onClick={(e) => { e.stopPropagation(); setFeedTab(tab); }}
                  >
                    {tab === "all"
                      ? "All"
                      : tab === "agents"
                        ? "Agents (4)"
                        : tab === "clearances"
                          ? `Clearances (${Number(f.approved || 0) + Number(f.refused || 0)})`
                          : `Instructions (${Number(f.instructions || 0)})`}
                  </button>
                ))}
              </div>
            </div>
            {feedTab === "agents" ? (
              wiredAgents.map((ag) => (
                <div key={ag.role} className="atc-verdict">
                  <div className="atc-verdict-head">
                    <span className="atc-verdict-title">
                      <span className="atc-verdict-role">{ag.role}</span>
                      <span>{ag.name}</span>
                    </span>
                    <span style={{ display: "flex", alignItems: "center", gap: 6, flexShrink: 0 }}>
                      <span className="atc-mono" style={{ fontSize: 10.5, color: "#6b6b6b" }}>
                        {ag.turns}t{ag.tokens ? ` · ${(ag.tokens / 1000).toFixed(1)}k tok` : ""}{ag.ts ? ` · ${relAge(ag.ts, nowMs)}` : ""}
                      </span>
                      <span className={`atc-tag ${ag.active ? "atc-tag-ink" : ""}`}>
                        {ag.place.charAt(0).toUpperCase() + ag.place.slice(1)}
                      </span>
                    </span>
                  </div>
                  <div style={{ fontSize: 12, color: "#333333", lineHeight: 1.4, whiteSpace: "normal" }}>
                    {ag.active
                      ? "Running live agent turn against Sydney sector via MCP…"
                      : ag.reply || "Standing by for System 1 escalation."}
                  </div>
                </div>
              ))
            ) : feedItems.length === 0 ? (
              <div className="atc-verdict">
                <div className="atc-verdict-head"><span>Listening for live Sydney activity…</span><span className="atc-tag">Armed</span></div>
                <div className="atc-ellipsis">Select any aircraft and press a controller command above to test System 0 live.</div>
              </div>
            ) : (
              feedItems.map((it) => {
                const isFeedSel = selectedFeed?.id === it.id;
                return (
                  <div
                    key={it.id}
                    className={`atc-verdict atc-verdict-click ${isFeedSel ? "atc-verdict-sel" : ""}`}
                    onClick={(e) => {
                      e.stopPropagation();
                      if (it.cs) {
                        setPicked(it.cs);
                        setSelectedFeed(isFeedSel ? null : { id: it.id, cs: it.cs, hdg: it.hdg, alt: it.alt, label: it.badge });
                      }
                    }}
                  >
                    <div className="atc-verdict-head">
                      <span className="atc-verdict-title">
                        <span className="atc-verdict-role">{it.tag}</span>
                        <span>{it.title}</span>
                      </span>
                      <span style={{ display: "flex", alignItems: "center", gap: 6, flexShrink: 0 }}>
                        <span className="atc-mono" style={{ fontSize: 10.5, color: "#6b6b6b" }}>{relAge(it.ts, nowMs)}</span>
                        <span className={`atc-tag ${it.ok ? "atc-tag-ink" : ""}`}>{it.badge}</span>
                      </span>
                    </div>
                    <div className="atc-ellipsis">{it.why}</div>
                  </div>
                );
              })
            )}
          </div>
        </div>
      </div>

      <div className="atc-foot">
        <span>Live public ADS-B data for Sydney (SYD). Research demo; no aircraft receives instructions.</span>
        <span className="atc-mono">27/27 invariants proved · 9/9 Verus modules · 27/27 Quint + 299/299 Verus in Lean 4</span>
      </div>
    </div>
  );
}

start(<div className="atc-standalone-shell"><LiveAtcApp /></div>);
