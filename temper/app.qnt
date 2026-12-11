module clearance_record {
  import temper.* from "./temper"

  type ClearanceId = Id
  type Verdict = Approved | Refused
  type Row = {
    verdict: Verdict,
    callsign: str,
    role: str,
    source: str,
    alt: int,
    hdg: int,
    spd: int,
    priority: int,
    during_emergency: bool,
    safe: bool,
    violations: int,
    steps: int,
    min_alt_ft: int,
    age_s: int,
    why: str,
    conflict_with: str,
    read_back: bool,
  }
  type Msg = NoMsgs
  type Ask = NoAsks
  type FileIn = {
    approved: bool,
    callsign: str,
    role: str,
    source: str,
    alt: int,
    hdg: int,
    spd: int,
    priority: int,
    during_emergency: bool,
    violations: int,
    steps: int,
    min_alt_ft: int,
    age_s: int,
    why: str,
    conflict_with: str,
  }

  pure val record: RecordDecl = { name: "Clearance", status: "verdict" }
  pure val moves: List[MoveDecl[Verdict]] = [
    { name: "file", from: FirstMove },
    { name: "read_back", from: Statuses([Approved]) },
  ]
  pure val marks: List[Mark] = [
    MoveSays({ move: "file", says: "System 0 files the verdict on one 4D clearance request." }),
    MoveSays({ move: "read_back", says: "The pilot read the clearance back." }),
    StatusSays({ status: "Approved", says: "Approved" }),
    StatusSays({ status: "Refused", says: "Refused" }),
    FieldSays({ field: "callsign", says: "Callsign" }),
    FieldSays({ field: "role", says: "Controller" }),
    FieldSays({ field: "source", says: "Asked by" }),
    FieldSays({ field: "alt", says: "Target altitude (ft, -1 keeps)" }),
    FieldSays({ field: "hdg", says: "Target heading (deg, -1 keeps)" }),
    FieldSays({ field: "spd", says: "Target speed (kt, -1 keeps)" }),
    FieldSays({ field: "priority", says: "Priority" }),
    FieldSays({ field: "during_emergency", says: "Asked during a sector emergency" }),
    FieldSays({ field: "safe", says: "Safe" }),
    FieldSays({ field: "violations", says: "Separation or floor violations found" }),
    FieldSays({ field: "steps", says: "Steps checked" }),
    FieldSays({ field: "min_alt_ft", says: "Lowest altitude on the cleared path (ft)" }),
    FieldSays({ field: "age_s", says: "Picture age (s)" }),
    FieldSays({ field: "why", says: "Reason" }),
    FieldSays({ field: "conflict_with", says: "Conflicts with" }),
    FieldSays({ field: "read_back", says: "Read back" }),
    Indexed("callsign"),
    Indexed("role"),
    Indexed("source"),
  ]

  pure def file_guard(i: FileIn, c: Ctx): bool = and {
    require(not(by_request(c)), "Only System 0's separation check files a clearance."),
    require(
      not(i.approved) or (i.violations == 0 and i.steps == 21 and i.min_alt_ft >= 3000 and i.age_s >= 0 and i.age_s <= 90),
      "An approved clearance keeps separation and the 3,000 ft floor at all 21 steps on a picture at most 90 s old."
    ),
    require(not(i.approved) or not(i.during_emergency) or i.priority >= 100, "No routine clearance is approved during a sector emergency."),
  }
  pure def file_apply(i: FileIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      verdict: if (i.approved) Approved else Refused,
      callsign: i.callsign,
      role: i.role,
      source: i.source,
      alt: i.alt,
      hdg: i.hdg,
      spd: i.spd,
      priority: i.priority,
      during_emergency: i.during_emergency,
      safe: i.approved,
      violations: i.violations,
      steps: i.steps,
      min_alt_ft: i.min_alt_ft,
      age_s: i.age_s,
      why: i.why,
      conflict_with: i.conflict_with,
      read_back: false,
    },
    follow: [],
  }

  pure def read_back_guard(t: Row, i: NoInput, c: Ctx): bool = and {
    require(is_person(c) or is_agent(c), "A person or their agent records a read-back."),
    require(t.verdict == Approved, "Only an approved clearance may be read back."),
    require(not(t.read_back), "This clearance was already read back."),
  }
  pure def read_back_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, read_back: true },
    follow: [],
  }

  val refused_is_never_safe: bool = rule(
    every(clearance_record_rows, k => (k.verdict == Approved) iff k.safe),
    "A refused clearance is never marked safe, and an approved one always is."
  )
  val approved_keeps_separation_and_floor: bool = rule(
    every(clearance_record_rows, k => k.verdict == Approved implies (k.violations == 0 and k.steps == 21 and k.min_alt_ft >= 3000 and k.age_s >= 0 and k.age_s <= 90)),
    "Every approved clearance keeps 5 nm or 1,000 ft from all traffic and the 3,000 ft floor at all 21 steps, on a picture at most 90 s old."
  )
  val approved_respects_emergency: bool = rule(
    every(clearance_record_rows, k => (k.verdict == Approved and k.during_emergency) implies k.priority >= 100),
    "No routine clearance is approved while a sector emergency is active."
  )
  pure def verdict_is_final(before: Row, after_move: Row): bool = step_rule(
    after_move.verdict == before.verdict and after_move.safe == before.safe and after_move.callsign == before.callsign and after_move.min_alt_ft == before.min_alt_ft,
    "A clearance's verdict is final: a refusal never becomes an approval."
  )
  pure def read_back_stays(before: Row, after_move: Row): bool = step_rule(
    after_move.read_back or not(before.read_back),
    "A read-back is never taken back."
  )

  val only_approved_clearances_read_back: bool = rule(
    every(clearance_record_rows, k => k.read_back implies k.verdict == Approved),
    "Only an approved clearance may be read back."
  )
  // temper:generated begin
  // temper:generated end
}

module instruction_record {
  import temper.* from "./temper"

  type InstructionId = Id
  type Outcome = Done | Declined
  type Row = {
    outcome: Outcome,
    order: int,
    role: str,
    callsign: str,
    runway: int,
    source: str,
    why: str,
    role_ok: bool,
    priority: int,
    during_emergency: bool,
  }
  type Msg = NoMsgs
  type Ask = NoAsks
  type LogIn = {
    ok: bool,
    order: int,
    role: str,
    callsign: str,
    runway: int,
    source: str,
    why: str,
    role_ok: bool,
    priority: int,
    during_emergency: bool,
  }

  pure val record: RecordDecl = { name: "Instruction", status: "outcome" }
  pure val moves: List[MoveDecl[Outcome]] = [
    { name: "log", from: FirstMove },
  ]
  pure val marks: List[Mark] = [
    MoveSays({ move: "log", says: "System 0 logs a controller's runway, handoff or emergency instruction and its outcome." }),
    StatusSays({ status: "Done", says: "Approved" }),
    StatusSays({ status: "Declined", says: "Refused" }),
    FieldSays({ field: "order", says: "Instruction" }),
    FieldSays({ field: "role", says: "Controller" }),
    FieldSays({ field: "callsign", says: "Callsign" }),
    FieldSays({ field: "runway", says: "Runway" }),
    FieldSays({ field: "source", says: "Asked by" }),
    FieldSays({ field: "why", says: "Reason" }),
    FieldSays({ field: "role_ok", says: "Controller holds the authority" }),
    FieldSays({ field: "priority", says: "Priority" }),
    FieldSays({ field: "during_emergency", says: "During a sector emergency" }),
    Indexed("callsign"),
    Indexed("role"),
    Indexed("order"),
  ]

  pure def log_guard(i: LogIn, c: Ctx): bool = and {
    require(not(by_request(c)), "Only System 0 logs an instruction."),
    require(not(i.ok) or i.role_ok, "An approved instruction comes from the controller that owns it."),
    require(not(i.ok and (i.order == 4 or i.order == 5 or i.order == 10)) or i.role == "TWR", "Only Tower clears, vacates or registers a runway."),
    require(not(i.ok and i.order == 4 and i.during_emergency) or i.priority >= 100, "No routine flight is cleared onto a runway during an emergency."),
  }
  pure def log_apply(i: LogIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      outcome: if (i.ok) Done else Declined,
      order: i.order,
      role: i.role,
      callsign: i.callsign,
      runway: i.runway,
      source: i.source,
      why: i.why,
      role_ok: i.role_ok,
      priority: i.priority,
      during_emergency: i.during_emergency,
    },
    follow: [],
  }

  val done_has_authority: bool = rule(
    every(instruction_record_rows, n => n.outcome == Done implies n.role_ok),
    "Every approved instruction came from the controller role that owns it."
  )
  val runway_moves_are_towers: bool = rule(
    every(instruction_record_rows, n => (n.outcome == Done and (n.order == 4 or n.order == 5 or n.order == 10)) implies n.role == "TWR"),
    "Only Tower ever cleared, vacated or registered a runway."
  )
  val runway_respects_emergency: bool = rule(
    every(instruction_record_rows, n => (n.outcome == Done and n.order == 4 and n.during_emergency) implies n.priority >= 100),
    "No routine flight was cleared onto a runway during a sector emergency."
  )
  // temper:generated begin
  // temper:generated end
}

module turn_record {
  import temper.* from "./temper"

  type TurnId = Id
  type Status = | Written
  // role: user, assistant, tool or summary. parent: the turn before it in this session ("turn-0" for the first).
  // tool: for a tool turn, the call it answers; for an assistant turn, the calls it asked for, comma-joined by the model.
  type Row = { status: Status, parent: str, role: str, content: str, tool: str, model: str, tokens_in: int, tokens_out: int }
  type Msg = NoMsgs
  type Ask = NoAsks

  pure val record: RecordDecl = { name: "Turn", status: "status" }
  pure val moves: List[MoveDecl[Status]] = []
  pure val marks: List[Mark] = [ChildOf("Session")]
  // temper:generated begin
  // temper:generated end
}


module toolcall_record {
  import temper.* from "./temper"

  type ToolCallId = Id
  type Status = Waiting | Running | Done | Failed | Denied
  type Row = { status: Status, turn: str, tool: str, args: str, exit_code: int, output: str }
  type Msg = NoMsgs
  type Ask = NoAsks

  pure val record: RecordDecl = { name: "ToolCall", status: "status" }
  pure val moves: List[MoveDecl[Status]] = []
  pure val marks: List[Mark] = [ChildOf("Session")]
  // temper:generated begin
  // temper:generated end
}


module computer_record {
  import temper.* from "./temper"

  type ComputerId = Id
  // Ready: running. Paused: suspended by Tensorlake, its disk kept; the next call resumes it (about 0.5 s). Ended: deleted.
  type Status = Ready | Paused | Ended
  type Row = { status: Status, sandbox: str }
  type Msg = NoMsgs
  type Ask = NoAsks

  pure val record: RecordDecl = { name: "Computer", status: "status" }
  pure val moves: List[MoveDecl[Status]] = []
  pure val marks: List[Mark] = [ChildOf("Session")]
  // temper:generated begin
  // temper:generated end
}


module agent_record {
  import temper.* from "./temper"

  type AgentId = Id
  type Status = Ready | Paused
  // provider: OpenAI, Anthropic or Codex (the person's ChatGPT sign-in, which turn_runner calls straight at ChatGPT's
  // Codex backend), each its own destination and key. OpenRouter is retired (28 Nov 2026): its variant
  // stays only so the moves recorded with it still read; it has no destination. The row
  // keeps its wire name, which turn_runner reads. tools: the tools it may call ("bash" runs on its session's computer).
  // approve: the ones a person approves each time.
  type Provider = OpenAI | Anthropic | OpenRouter | Codex
  type Row = { status: Status, name: str, soul: str, provider: str, model: str, tools: Set[str], approve: Set[str], sessions: int }
  type Msg = DoOpen({ title: str, text: str, soul: str, provider: str, model: str, tools: Set[str], approve: Set[str] })
  type Ask = NoAsks
  type SetIn = { name: str, soul: str, provider: Provider, model: str, tools: Set[str], approve: Set[str] }
  // text: the session's first ask, sent with its making so the run starts in the same move ("" opens it idle).
  type StartIn = { title: str, text: str }

  pure val record: RecordDecl = { name: "Agent", status: "status" }
  pure val moves: List[MoveDecl[Status]] = [
    { name: "create", from: FirstMove },
    { name: "revise", from: Statuses([Ready, Paused]) },
    { name: "start_session", from: Statuses([Ready]) },
    { name: "pause", from: Statuses([Ready]) },
    { name: "resume", from: Statuses([Paused]) },
  ]
  pure def provider_name(p: Provider): str = if (p == OpenAI) "openai" else if (p == Anthropic) "anthropic" else if (p == Codex) "codex" else "openrouter"
  pure def create_guard(i: SetIn, c: Ctx): bool = and {
    require(i.name != "" and i.model != "", "An agent has a name and a model."),
  }
  pure def create_apply(i: SetIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      status: Ready, name: i.name, soul: i.soul, provider: provider_name(i.provider), model: i.model, tools: i.tools,
      approve: i.approve, sessions: 0,
    },
    follow: [],
  }
  // Swapping the model or provider here changes the sessions it starts next; a live session swaps with swap_model.
  pure def revise_guard(t: Row, i: SetIn, c: Ctx): bool = and {
    require(i.name != "" and i.model != "", "An agent has a name and a model."),
  }
  pure def revise_apply(t: Row, i: SetIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t, name: i.name, soul: i.soul, provider: provider_name(i.provider), model: i.model, tools: i.tools, approve: i.approve,
    },
    follow: [],
  }
  pure def start_session_guard(t: Row, i: StartIn, c: Ctx): bool = true
  pure def start_session_apply(t: Row, i: StartIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, sessions: t.sessions + 1 },
    follow: [Make({
      record: "Session", id: minted_id(c),
      msg: DoOpen({
        title: i.title, text: i.text, soul: t.soul, provider: t.provider, model: t.model, tools: t.tools, approve: t.approve,
      }),
      paths: no_paths,
    })],
  }
  pure def pause_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def pause_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, status: Paused }, follow: [] }
  pure def resume_guard(t: Row, i: NoInput, c: Ctx): bool = true
  pure def resume_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = { next: { ...t, status: Ready }, follow: [] }
  // temper:generated begin
  // temper:generated end
}


module session_record {
  import temper.* from "./temper"
  import turn_record as turn_record
  import toolcall_record as toolcall_record
  import computer_record as computer_record
  import agent_record as agent_record

  type SessionId = Id
  type Status = Idle | Starting | Thinking | Calling | Acting | Connecting | WaitingApproval | Compacting | Backoff | Done | Failed | Deleted
  // What the model is sent each turn, provider-neutral: turn_runner writes it in the provider's own wire format.
  type Entry = { role: str, content: str, call_id: str, call_ids: List[str], call_names: List[str], call_args: List[str] }
  type Row = {
    status: Status,
    agent: agent_record::AgentId,
    title: str, soul: str, provider: str, model: str, tools: Set[str], approve: Set[str],
    history: List[Entry],
    turns: int,
    steps: int,
    // The model's tool calls not yet ended, in the order it asked; the head is the one being decided or run.
    queue_ids: List[str], queue_names: List[str], queue_args: List[str],
    asked_in: str,
    computer: str,
    computer_paused: bool,
    tokens_in: int, tokens_out: int,
    // tokens_cached: how many of tokens_in the provider read from its prompt cache.
    tokens_cached: int,
    reply: str,
    why: str,
    // epoch: which run the session's module calls belong to. A stop, a stall or a delete starts a new one, so an answer
    // to a call made before it (each module echoes the run it was asked in) moves nothing.
    epoch: int,
    // pending: what a person said while the session worked, not yet sent to the model. It goes at the next model step,
    // or as the next turn when this one ends.
    pending: str,
    // retries: how many times this run's model call waited out a busy provider (Backoff).
    retries: int,
    // briefing_wait: milliseconds from the last arming of the morning timer to the next 8:00 in New York.
    briefing_wait: Millis,
    // model_box: retired 29 Nov 2026, when Codex turns stopped running in a sandbox; it stays so recorded rows still read.
    model_box: str,
  }
  type Msg = NoMsgs
  type TurnIn = { provider: str, model: str, soul: str, max_tokens: int, computer: bool, unikon: bool, compact: bool, history: List[Entry], epoch: int, computer_up: bool }
  type ComputerIn = { op: str, sandbox: str, paused: bool, call: str, args: str, unikon: bool }
  // One unikon tool call: its id and the model's input, {"tool": .., "arguments": {..}}.
  type UnikonIn = { call: str, args: str, sandbox: str, paused: bool }
  type Ask = | AskModel(TurnIn) | AskComputer(ComputerIn) | AskUnikon(UnikonIn)
  // One model answer: its id, stop ("tool_use", "end", or why it failed), text, tool calls and token use; and kept, the history as the model will be shown it again (each
  // result and call input it has read cut to its start), which the session keeps in place of what it sent, so a row
  // holds only what a later step can use. kept is empty when the module cuts nothing (the session keeps its own).
  type TurnOut = { message: str, stop: str, text: str, call_ids: List[str], call_names: List[str], call_args: List[str], tokens_in: int, tokens_out: int, tokens_cached: int, epoch: int, kept: List[Entry] }
  type ComputerOut = { sandbox: str, exit_code: int, stdout: str, stderr: str, call: str }
  type OpenIn = { title: str, text: str, soul: str, provider: str, model: str, tools: Set[str], approve: Set[str] }
  type AskIn = { text: str }
  type CallIn = { call: str }
  // The same variants as an agent's: a move's generated cases name a sum's variants unqualified, so each record declares it.
  type Provider = OpenAI | Anthropic | OpenRouter | Codex
  type SwapIn = { provider: Provider, model: str }
  pure def provider_name(p: Provider): str = if (p == OpenAI) "openai" else if (p == Anthropic) "anthropic" else if (p == Codex) "codex" else "openrouter"
  // One answer's token cap (room for a tool call that writes an app's files), model calls one ask may take (measured
  // 27 Nov: Seed evolving itself took 27 steps to its first build and 13 more to read and fix one refusal, so 100
  // holds two fix rounds; a looping model still stops, and Stop ends one sooner), and history entries kept before
  // the session asks the model to summarise them: 32, since the history lives on the session's row, rewritten on every
  // move (at 40 entries of up to 32 KiB one row reached 347 KB on 28 Nov and filled the app's 256 MiB index). Constants,
  // not an agent's inputs: each input multiplies the cases admission's search tries, 15,000 at most per move.
  pure val max_tokens: int = 16000
  // A busy provider (402, 408, 429 or 5xx) is waited out this many times a run, two minutes each,
  // since a provider that refuses a call for load usually answers again within minutes.
  pure val max_retries: int = 3
  pure val max_steps: int = 100
  pure val compact_after: int = 32

  pure val record: RecordDecl = { name: "Session", status: "status" }
  // Sessions made before epoch and pending existed read them as these.
  pure val initial: { tokens_cached: int, epoch: int, pending: str, retries: int, briefing_wait: Millis, model_box: str } = { tokens_cached: 0, epoch: 0, pending: "", retries: 0, briefing_wait: milliseconds(0), model_box: "" }
  pure val moves: List[MoveDecl[Status]] = [
    { name: "open", from: FirstMove },
    { name: "ask", from: Statuses([Idle, Failed]) },
    { name: "wake", from: Statuses([Idle, Failed]) },
    { name: "steer", from: Statuses([Thinking, Calling, Acting, Connecting, WaitingApproval, Compacting, Backoff]) },
    { name: "stop", from: Statuses([Thinking, Calling, Compacting, Backoff]) },
    { name: "stop_call", from: Statuses([Acting, Connecting, WaitingApproval]) },
    { name: "stalled", from: Statuses([Thinking, Calling, Compacting]) },
    { name: "stalled_call", from: Statuses([Acting, Connecting]) },
    { name: "delete", from: Statuses([Idle, Starting, Thinking, Calling, Acting, Connecting, WaitingApproval, Compacting, Backoff, Done, Failed]) },
    { name: "answered_tools", from: Statuses([Thinking]) },
    { name: "answered", from: Statuses([Thinking]) },
    { name: "compacted", from: Statuses([Compacting]) },
    { name: "turn_refused", from: Statuses([Thinking, Compacting]) },
    { name: "turn_failed", from: Statuses([Thinking, Compacting]) },
    { name: "next_tool", from: Statuses([Calling]) },
    // Connecting too: a unikon answer that ran on the computer ends through these (unikon_paths).
    { name: "tool_done", from: Statuses([Acting, Connecting]) },
    { name: "tool_done_again", from: Statuses([Acting, Connecting]) },
    { name: "tool_refused", from: Statuses([Acting]) },
    { name: "tool_answered", from: Statuses([Connecting]) },
    { name: "tool_failed", from: Statuses([Acting, Connecting]) },
    { name: "approve", from: Statuses([WaitingApproval]) },
    { name: "deny", from: Statuses([WaitingApproval]) },
    { name: "swap_model", from: Statuses([Idle, Failed, WaitingApproval, Backoff]) },
    { name: "pause_computer", from: Statuses([Idle]) },
    { name: "computer_paused", from: Statuses([Idle, Thinking, Calling, Acting, Connecting, WaitingApproval, Compacting, Backoff, Failed]) },
    { name: "close", from: Statuses([Idle, Failed]) },
    { name: "computer_ended", from: Statuses([Done, Deleted]) },
    { name: "schedule_briefing", from: Statuses([Idle, Failed]) },
    { name: "stop_briefing", from: Statuses([Idle, Failed]) },
    { name: "morning", from: Statuses([Idle, Failed, Thinking, Calling, Acting, Connecting, WaitingApproval, Compacting, Backoff]) },
    { name: "retry_turn", from: Statuses([Backoff]) },
    { name: "begin", from: Statuses([Idle, Failed]) },
    { name: "kickoff", from: Statuses([Starting]) },
  ]
  // The daily briefing: a person schedules it on one session, and each morning at 8, New York time, morning asks
  // briefing_ask in that session and arms itself for the next morning (a timer fires once per arming). The timer
  // lives on the session, not the Agent, so only the timer starts it: a session made by a message from another record
  // would need a CallerApp permit, which any app, not only this one, holds. A timer fires its move as whoever armed it
  // (28 Nov: morning was refused under a CallerApp-only permit), so morning, begin and retry_turn are in the person
  // permits, and each is guarded on its cause (by_timer, by_intent), so nobody makes one by asking.
  pure val timers: List[TimerDecl] = [
    { name: "morning_briefing", fires: "morning", when: WaitFromRecord },
  ]
  pure def morning_briefing_wait(t: Row): Millis = t.briefing_wait
  // Milliseconds from now to the next 8:00 in New York: 12:00 UTC in daylight time (from the second Sunday of March to
  // the first Sunday of November), else 13:00 UTC. A wait, not CronAt, because the kernel cannot arm a cron timer yet
  // (its cron_next answers NoCronFunction: schedule_briefing was refused on 28 Nov). utc_weekday is 1 Monday to 7 Sunday.
  // A duration must be written as a literal and only ints add, so the wait is the minutes to go (1 to 1440), added to
  // now one binary digit at a time, as the time between now and then. Daylight time is read at arming, so the morning
  // after a switch comes an hour off.
  pure def until_ny_eight(now: Time): Millis = {
    val month = utc_month(now)
    val last_sunday = utc_day(now) - utc_weekday(now) % 7
    val daylight = or { month > 3 and month < 11, month == 3 and last_sunday >= 8, month == 11 and last_sunday < 1 }
    val eight = (if (daylight) 12 else 13) * 60
    val to_go = (eight + 1440 - (utc_hour(now) * 60 + utc_minute(now)) - 1) % 1440 + 1
    val t1 = add_if(now, to_go / 1024 % 2 == 1, minutes(1024))
    val t2 = add_if(t1, to_go / 512 % 2 == 1, minutes(512))
    val t3 = add_if(t2, to_go / 256 % 2 == 1, minutes(256))
    val t4 = add_if(t3, to_go / 128 % 2 == 1, minutes(128))
    val t5 = add_if(t4, to_go / 64 % 2 == 1, minutes(64))
    val t6 = add_if(t5, to_go / 32 % 2 == 1, minutes(32))
    val t7 = add_if(t6, to_go / 16 % 2 == 1, minutes(16))
    val t8 = add_if(t7, to_go / 8 % 2 == 1, minutes(8))
    val t9 = add_if(t8, to_go / 4 % 2 == 1, minutes(4))
    val t10 = add_if(t9, to_go / 2 % 2 == 1, minutes(2))
    val t11 = add_if(t10, to_go % 2 == 1, minutes(1))
    between(now, t11)
  }
  pure def add_if(t: Time, on: bool, d: Millis): Time = if (on) after(t, d) else t
  pure val briefing_ask: str = "Morning briefing. Write Rita today's briefing and publish it, in this order:
1. bash: date -u +%F for today's date, and date -u -d '-24 hours' +%FT%TZ for the time a day ago.
2. unikon app_history with app a29uu3cl6038 and since that time, and inspect_app with app a29uu3cl6038 and thing session: what you did since yesterday's briefing (sessions run, apps made or changed, each with its link). Leave out this briefing session.
3. What waits on Rita: your sessions that wait for her approval or failed, and records in her apps that name her in waiting_on.
4. inspect_app with app a29uu3cl6038 and thing memory: what you remember about her.
5. unikon use_app with app a29uu3cl6038, thing briefing, move publish and input date, what_i_did, whats_waiting and owner_prefs, each a few short plain sentences, then read the record back.
Reply with the briefing in a few lines."
  // A computer idle 10 minutes is suspended. Reason: Tensorlake bills a running sandbox by the second, and a suspended one
  // keeps its disk, so the workspace persists and costs nothing while nobody uses it.
  pure val status_timers: List[StatusTimer[Status]] = [
    { name: "idle_computer", while_in: Idle, after: minutes(10), fires: "pause_computer" },
    // A watchdog on each status that waits on a module: 20 minutes with no answer ends the run as Failed, so a dropped
    // answer cannot hold a session forever. Reason: the longest module call is unikon_door's three door calls of 300 s
    // each (15 min), and every other call is shorter. WaitingApproval has none: it waits on a person, who has no deadline.
    { name: "thinking_watch", while_in: Thinking, after: minutes(20), fires: "stalled" },
    { name: "calling_watch", while_in: Calling, after: minutes(20), fires: "stalled" },
    { name: "acting_watch", while_in: Acting, after: minutes(20), fires: "stalled_call" },
    { name: "connecting_watch", while_in: Connecting, after: minutes(20), fires: "stalled_call" },
    { name: "compacting_watch", while_in: Compacting, after: minutes(20), fires: "stalled" },
    { name: "backoff_wait", while_in: Backoff, after: minutes(2), fires: "retry_turn" },
  ]
  pure val model_paths: ModulePaths = {
    applied: ["answered_tools", "answered", "turn_refused"], failed: ["turn_failed"], unknown: ["turn_failed"], refused: ["turn_failed"],
  }
  pure val compact_paths: ModulePaths = {
    applied: ["compacted", "turn_refused"], failed: ["turn_failed"], unknown: ["turn_failed"], refused: ["turn_failed"],
  }
  pure val exec_paths: ModulePaths = {
    applied: ["tool_done_again", "tool_done", "tool_refused"], failed: ["tool_failed"], unknown: ["tool_failed"], refused: ["tool_failed"],
  }
  pure val unikon_paths: ModulePaths = {
    // An answer that ran on the computer (a credential, a long answer, a jq filter) ends as a bash call's does, so the
    // session keeps the computer unikon_door made or woke.
    applied: ["tool_answered", "tool_done_again", "tool_done"], failed: ["tool_failed"], unknown: ["tool_failed"], refused: ["tool_failed"],
  }
  pure val pause_paths: ModulePaths = { applied: ["computer_paused"], failed: [], unknown: [], refused: [] }
  pure val end_paths: ModulePaths = { applied: ["computer_ended"], failed: [], unknown: [], refused: [] }

  // ---- helpers over the session's own row
  pure def key_of(n: int): str = format("turn-{}", [as_text(n)])
  pure def rest_of(q: List[str]): List[str] = if (q.length() == 0) q else q.tail()
  pure def head_of(q: List[str]): str = if (q.length() == 0) "" else q.head()
  pure def ask_model(t: Row, history: List[Entry], compact: bool): Ask = AskModel({
    provider: t.provider, model: t.model, soul: t.soul, max_tokens: max_tokens, computer: t.tools.contains("bash"), unikon: t.tools.contains("unikon"),
    compact: compact, history: history, epoch: t.epoch,
    // computer_up: the session's computer runs. turn_runner reads it no more (29 Nov: unikon_door starts the computer an
    // answer needs), and TurnIn keeps it so the asks recorded with it still read.
    computer_up: t.computer != "" and not(t.computer_paused),
  })
  // The history after a model answer: what the module kept, when it is the history it was sent, cut; else the session's own.
  pure def kept_or(t: Row, i: TurnOut): List[Entry] = if (i.kept.length() == t.history.length()) i.kept else t.history
  // The spec, not the module, decides each call: a tool the agent holds no grant for is answered "refuse" by the module
  // with no door call, so the model is told why.
  pure def ask_computer(t: Row): Ask = AskComputer({
    op: if (t.tools.contains(head_of(t.queue_names))) "exec" else "refuse",
    sandbox: t.computer, paused: t.computer_paused, call: head_of(t.queue_ids), args: head_of(t.queue_args),
    // No command carries the owner's UniKon credential: an agent granted "unikon" calls the connector through its own
    // tool and unikon_door, so the key never reaches the computer (Rita, 27 Nov).
    unikon: false,
  })
  // A granted unikon call goes to unikon_door; every other call (an ungranted one too, refused there) to computer_door.
  pure def calls_unikon(t: Row): bool = head_of(t.queue_names) == "unikon" and t.tools.contains("unikon")
  // The session's computer goes too, for an answer that needs it: a credential put there off the record, a long answer
  // kept whole, a jq filter run over it. unikon_door makes or wakes it only then.
  pure def ask_unikon(t: Row): Ask = AskUnikon({ call: head_of(t.queue_ids), args: head_of(t.queue_args), sandbox: t.computer, paused: t.computer_paused })
  pure def said_entry(role: str, said: str): Entry = { role: role, content: said, call_id: "", call_ids: [], call_names: [], call_args: [] }
  pure def tool_entry(call: str, said: str): Entry = { role: "tool", content: said, call_id: call, call_ids: [], call_names: [], call_args: [] }
  // After the call at the head ends: the next call, else the next model turn, else stop at the agent's step limit. What a
  // person said meanwhile always gets its turn: past the limit it starts a fresh run of steps, as an ask does.
  // A history grown past compact_after is summarised first, and the turn goes on from the summary (compacted).
  pure def after_call(t: Row): Status =
    if (rest_of(t.queue_ids).length() > 0) Calling
    else if (t.steps < max_steps or t.pending != "") (if (t.history.length() + 1 > compact_after) Compacting else Thinking)
    else Idle
  pure def why_after(place: Status): str = if (place == Idle) "Stopped at the agent's step limit." else ""
  pure def steps_after(t: Row, place: Status): int = if (place == Thinking) (if (t.steps < max_steps) t.steps + 1 else 1) else t.steps
  // The history the model is sent next: what a person said while the session worked goes after the tools' answers.
  pure def with_pending(h: List[Entry], p: str): List[Entry] = if (p == "") h else h.append(said_entry("user", p))
  // The history's last entry.
  pure def last_entry(h: List[Entry]): Entry = h.foldl(said_entry("user", ""), (kept, e) => e)
  pure def joined(p: str, text: str): str = if (p == "") text else format("{}

{}", [p, text])
  pure val stopped_said: str = "Stopped before this call ended."
  // A stopped run's history: each call still queued is answered as stopped (a provider refuses a call with no answer),
  // then what the person said meanwhile.
  pure def halted_history(t: Row): List[Entry] =
    with_pending(t.queue_ids.foldl(t.history, (h, id) => h.append(tool_entry(id, stopped_said))), t.pending)
  // The history after the head call's answer, and the pending text once the model is asked.
  pure def history_after(t: Row, place: Status, entry: Entry): List[Entry] =
    if (place == Thinking) with_pending(t.history.append(entry), t.pending) else t.history.append(entry)
  pure def pending_after(t: Row, place: Status): str = if (place == Thinking) "" else t.pending

  pure def open_guard(i: OpenIn, c: Ctx): bool = require(by_message(c), "An agent opens a session.")
  pure def open_apply(i: OpenIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val place = if (i.text == "") Idle else Starting
    {
      next: {
        status: place, agent: sender(c), title: i.title, soul: i.soul, provider: i.provider, model: i.model,
        tools: i.tools, approve: i.approve, history: [], turns: 0, steps: 0,
        queue_ids: [], queue_names: [], queue_args: [], asked_in: "", computer: "", computer_paused: false, tokens_in: 0, tokens_out: 0,
        tokens_cached: 0, reply: "", why: "", epoch: 0, pending: i.text, retries: 0, briefing_wait: milliseconds(0), model_box: "",
      },
      follow: if (place == Starting) [Intent(DoKickoff(Nothing))] else [],
    }
  }

  // ---- ask: one user turn, then the model.
  pure def ask_guard(v: View, i: AskIn, c: Ctx): bool = require(i.text != "", "An ask says something.")
  pure def ask_apply(v: View, i: AskIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
        status: turn_record::Written, parent: key_of(v.self.turns), role: "user", content: i.text, tool: "", model: "", tokens_in: 0, tokens_out: 0,
      }),
      self: {
        ...v.self, status: Thinking, steps: 1, turns: v.self.turns + 1, reply: "", why: "", pending: "", retries: 0,
        history: with_pending(v.self.history, v.self.pending).append(said_entry("user", i.text)),
      },
    },
    follow: [RunModule({ mod: "turn_runner", input: ask_model(v.self, with_pending(v.self.history, v.self.pending).append(said_entry("user", i.text)), false), paths: model_paths })],
  }


  // ---- wake: the sector wakes a controller session on escalation. Resets per-cycle history to the fresh cycle prompt
  // so long-lived controller sessions stay bounded while permanent Turn and ToolCall records accumulate.
  pure def wake_guard(v: View, i: AskIn, c: Ctx): bool = and {
    require(by_message(c), "Only the sector wakes a controller session."),
    require(i.text != "", "A wake carries a cycle prompt."),
  }
  pure def wake_apply(v: View, i: AskIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    val cycle_history = [said_entry("user", i.text)]
    {
      next: {
        ...v,
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "user", content: i.text, tool: "", model: "", tokens_in: 0, tokens_out: 0,
        }),
        self: {
          ...v.self, status: Thinking, steps: 1, turns: v.self.turns + 1, reply: "", why: "", pending: "", retries: 0,
          history: cycle_history,
        },
      },
      follow: [RunModule({ mod: "turn_runner", input: ask_model(v.self, cycle_history, false), paths: model_paths })],
    }
  }

  // ---- kickoff: a session made with its first ask (start_session's text, kept in pending by open) asks it at once,
  // as ask does, so a new session never waits on a page to find it and send the ask after.
  pure def kickoff_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_intent(c), "A new session asks its first ask itself."),
    require(v.self.pending != "", "Something waits to be asked."),
  }
  pure def kickoff_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
        status: turn_record::Written, parent: key_of(v.self.turns), role: "user", content: v.self.pending, tool: "", model: "", tokens_in: 0, tokens_out: 0,
      }),
      self: {
        ...v.self, status: Thinking, steps: 1, turns: v.self.turns + 1, reply: "", why: "", pending: "", retries: 0,
        history: v.self.history.append(said_entry("user", v.self.pending)),
      },
    },
    follow: [RunModule({ mod: "turn_runner", input: ask_model(v.self, v.self.history.append(said_entry("user", v.self.pending)), false), paths: model_paths })],
  }

  // ---- steer: a person speaks while the session works. Their turn is written now; the model reads it at its next step,
  // or as the next turn when this one ends, so the composer never waits.
  pure def steer_guard(v: View, i: AskIn, c: Ctx): bool = require(i.text != "", "A steer says something.")
  pure def steer_apply(v: View, i: AskIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
        status: turn_record::Written, parent: key_of(v.self.turns), role: "user", content: i.text, tool: "", model: "", tokens_in: 0, tokens_out: 0,
      }),
      self: { ...v.self, turns: v.self.turns + 1, pending: joined(v.self.pending, i.text) },
    },
    follow: [],
  }

  // ---- the morning briefing (timers above).
  pure def schedule_briefing_guard(v: View, i: NoInput, c: Ctx): bool = require(by_request(c), "A person schedules the briefing.")
  pure def schedule_briefing_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, briefing_wait: until_ny_eight(c.now) } },
    follow: [ArmTimer({ timer: "morning_briefing", input: DoMorning(Nothing) })],
  }
  pure def stop_briefing_guard(v: View, i: NoInput, c: Ctx): bool = require(by_request(c), "A person stops the briefing.")
  pure def stop_briefing_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: v.self },
    follow: [CancelTimer("morning_briefing")],
  }
  // The ask is written as a steer is, so a session at work reads it at its next step; an idle one begins a run with it.
  pure def morning_guard(v: View, i: NoInput, c: Ctx): bool = require(by_timer(c), "Only the morning timer asks for the briefing.")
  pure def morning_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
        status: turn_record::Written, parent: key_of(v.self.turns), role: "user", content: briefing_ask, tool: "", model: "", tokens_in: 0, tokens_out: 0,
      }),
      self: { ...v.self, turns: v.self.turns + 1, pending: joined(v.self.pending, briefing_ask), briefing_wait: until_ny_eight(c.now) },
    },
    follow: [ArmTimer({ timer: "morning_briefing", input: DoMorning(Nothing) }), Intent(DoBegin(Nothing))],
  }
  // An idle session begins a run with what waits in pending, as ask does with its text.
  pure def begin_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_intent(c), "The session begins its own run."),
    require(v.self.pending != "", "Something waits to be asked."),
  }
  pure def begin_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      self: {
        ...v.self, status: Thinking, steps: 1, reply: "", why: "", pending: "", retries: 0,
        history: with_pending(v.self.history, v.self.pending),
      },
    },
    follow: [RunModule({ mod: "turn_runner", input: ask_model(v.self, with_pending(v.self.history, v.self.pending), false), paths: model_paths })],
  }

  // ---- stop: a person ends the run now. The session is Idle at once, and an answer still coming for the stopped run
  // moves nothing (its epoch or its call is no longer the session's). stop is for a run between tool calls, where no
  // ToolCall is out; stop_call for one at a call (running, or waiting on approval), whose ToolCall it marks stopped.
  pure def stop_guard(v: View, i: NoInput, c: Ctx): bool = require(by_request(c), "A person stops a session.")
  pure def stop_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      self: {
        ...v.self, status: Idle, epoch: v.self.epoch + 1, why: "Stopped.", history: halted_history(v.self), pending: "",
        queue_ids: [], queue_names: [], queue_args: [],
      },
    },
    follow: [],
  }
  pure def stop_call_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_request(c), "A person stops a session."),
    require(v.toolcall_record_rows.keys().contains(child_id(v.id, head_of(v.self.queue_ids))), "A call is out."),
  }
  pure def stop_call_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Failed, output: stopped_said,
        }),
        self: {
          ...v.self, status: Idle, epoch: v.self.epoch + 1, why: "Stopped.", history: halted_history(v.self), pending: "",
          queue_ids: [], queue_names: [], queue_args: [],
        },
      },
      follow: [],
    }
  }
  // ---- stalled: a status's watchdog found no answer in 20 minutes. The run ends as a stop does, but Failed, with why.
  pure val stalled_why: str = "No answer came for 20 minutes, so the run was stopped. Ask again."
  pure def stalled_guard(v: View, i: NoInput, c: Ctx): bool = require(by_timer(c), "A status's watchdog ends a stalled run.")
  pure def stalled_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      self: {
        ...v.self, status: Failed, epoch: v.self.epoch + 1, why: stalled_why, history: halted_history(v.self), pending: "",
        queue_ids: [], queue_names: [], queue_args: [],
      },
    },
    follow: [],
  }
  pure def stalled_call_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_timer(c), "A status's watchdog ends a stalled run."),
    require(v.toolcall_record_rows.keys().contains(child_id(v.id, head_of(v.self.queue_ids))), "A call is out."),
  }
  pure def stalled_call_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Failed, output: stopped_said,
        }),
        self: {
          ...v.self, status: Failed, epoch: v.self.epoch + 1, why: stalled_why, history: halted_history(v.self), pending: "",
          queue_ids: [], queue_names: [], queue_args: [],
        },
      },
      follow: [],
    }
  }
  // ---- delete: a person removes a session from any status. Its computer is ended; it leaves every list but its records stay.
  pure def delete_guard(v: View, i: NoInput, c: Ctx): bool = require(by_request(c), "A person deletes a session.")
  pure def delete_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, status: Deleted, epoch: v.self.epoch + 1, pending: "", queue_ids: [], queue_names: [], queue_args: [] } },
    follow: [RunModule({ mod: "computer_door", input: AskComputer({ op: "end", sandbox: v.self.computer, paused: false, call: "", args: "", unikon: false }), paths: end_paths })],
  }

  // ---- the model's answer
  pure def answered_tools_guard(v: View, i: TurnOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only turn_runner's answer ends a turn."),
    require(i.epoch == v.self.epoch, "The answer is to this run, not one a stop ended."),
    require(i.stop == "tool_use" and i.call_ids.length() > 0, "The model asked for tools."),
    require(i.call_names.length() == i.call_ids.length() and i.call_args.length() == i.call_ids.length(), "Each call has a name and input."),
  }
  // The first call starts in this same move, as next_tool would start it (a reply always holds one), so it costs no
  // move of its own; next_tool starts each call after it.
  pure def answered_tools_apply(v: View, i: TurnOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val queued = { ...v.self, queue_ids: i.call_ids, queue_names: i.call_names, queue_args: i.call_args }
    val uname = head_of(i.call_names)
    val waits = v.self.tools.contains(uname) and v.self.approve.contains(uname)
    val place = if (waits) WaitingApproval else if (calls_unikon(queued)) Connecting else Acting
    {
    next: {
      ...v,
      turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
        status: turn_record::Written, parent: key_of(v.self.turns), role: "assistant", content: i.text, tool: i.message, model: v.self.model,
        tokens_in: i.tokens_in, tokens_out: i.tokens_out,
      }),
      toolcall_record_rows: v.toolcall_record_rows.put(child_id(v.id, head_of(i.call_ids)), {
        status: if (waits) toolcall_record::Waiting else toolcall_record::Running,
        turn: key_of(v.self.turns + 1), tool: uname, args: head_of(i.call_args), exit_code: -1, output: "",
      }),
      self: {
        ...v.self, status: place, turns: v.self.turns + 1, asked_in: key_of(v.self.turns + 1),
        queue_ids: i.call_ids, queue_names: i.call_names, queue_args: i.call_args,
        history: kept_or(v.self, i).append({ role: "assistant", content: i.text, call_id: "", call_ids: i.call_ids, call_names: i.call_names, call_args: i.call_args }),
        tokens_in: v.self.tokens_in + i.tokens_in, tokens_out: v.self.tokens_out + i.tokens_out, tokens_cached: v.self.tokens_cached + i.tokens_cached,
      },
    },
    follow:
      if (place == Acting) [RunModule({ mod: "computer_door", input: ask_computer(queued), paths: exec_paths })]
      else if (place == Connecting) [RunModule({ mod: "unikon_door", input: ask_unikon(queued), paths: unikon_paths })]
      else [],
    }
  }
  pure def answered_guard(v: View, i: TurnOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only turn_runner's answer ends a turn."),
    require(i.epoch == v.self.epoch, "The answer is to this run, not one a stop ended."),
    require(i.stop == "end", "The model answered."),
  }
  // What a person said while the model worked becomes the next turn at once; else a long history is summarised.
  pure def answered_apply(v: View, i: TurnOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val place = if (v.self.pending != "") Thinking else if (v.self.history.length() + 1 > compact_after) Compacting else Idle
    val sent = with_pending(kept_or(v.self, i).append(said_entry("assistant", i.text)), v.self.pending)
    {
      next: {
        ...v,
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "assistant", content: i.text, tool: i.message, model: v.self.model,
          tokens_in: i.tokens_in, tokens_out: i.tokens_out,
        }),
        self: {
          ...v.self, status: place, turns: v.self.turns + 1, reply: i.text, history: sent, pending: "",
          steps: if (place == Thinking) 1 else v.self.steps,
          tokens_in: v.self.tokens_in + i.tokens_in, tokens_out: v.self.tokens_out + i.tokens_out, tokens_cached: v.self.tokens_cached + i.tokens_cached,
        },
      },
      follow:
        if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, sent, true), paths: compact_paths })]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, sent, false), paths: model_paths })]
        else [],
    }
  }
  // The summary replaces the history the model is sent; every turn before it stays in the session's Turns.
  pure def compacted_guard(v: View, i: TurnOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only turn_runner's answer compacts."),
    require(i.epoch == v.self.epoch, "The answer is to this run, not one a stop ended."),
    require(i.stop == "end" and i.text != "", "A compaction answers its summary."),
  }
  // A history that ends in the model's answer (answered wrote it, and reply holds it) was compacted after the turn:
  // that answer stays after the summary, so the person still sees it, and the session rests. Else the turn was
  // compacted mid-way and goes on from the summary.
  // The summary is its own role: the model is sent it as the person's words, and the interface shows it as a divider.
  pure def compacted_apply(v: View, i: TurnOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val last = last_entry(v.self.history)
    val ended = last == said_entry("assistant", v.self.reply)
    val summary = said_entry("summary", format("A summary of our conversation so far:
{}", [i.text]))
    val place = if (v.self.pending != "" or not(ended)) Thinking else Idle
    val sent = with_pending(if (ended) [summary, last] else [summary], v.self.pending)
    {
      next: {
        ...v,
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "summary", content: i.text, tool: "", model: v.self.model,
          tokens_in: i.tokens_in, tokens_out: i.tokens_out,
        }),
        self: {
          ...v.self, status: place, turns: v.self.turns + 1, history: sent, pending: "",
          steps: if (place != Thinking) v.self.steps else if (ended) 1 else steps_after(v.self, Thinking),
          tokens_in: v.self.tokens_in + i.tokens_in, tokens_out: v.self.tokens_out + i.tokens_out, tokens_cached: v.self.tokens_cached + i.tokens_cached,
        },
      },
      follow: if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, sent, false), paths: model_paths })] else [],
    }
  }
  // A provider's refusal or error status: the session fails with its reason, keeps its history, and may be asked again.
  // A busy provider (402, 408, 429, 5xx) is waited out in Backoff first, max_retries times a run.
  pure def turn_refused_guard(v: View, i: TurnOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only turn_runner's answer ends a turn."),
    require(i.epoch == v.self.epoch, "The answer is to this run, not one a stop ended."),
  }
  pure def provider_busy(stop: str): bool =
    stop == "http_402" or stop == "http_408" or stop == "http_429" or stop == "http_500" or stop == "http_502" or stop == "http_503"
    or stop == "http_504" or stop == "http_529"
  pure def turn_refused_apply(v: View, i: TurnOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val waits = provider_busy(i.stop) and v.self.retries < max_retries
    {
      next: {
        ...v,
        self: {
          ...v.self, status: if (waits) Backoff else Failed, retries: if (waits) v.self.retries + 1 else v.self.retries,
          why:
            if (waits) format("The model was busy ({}), so Seed tries again in two minutes.", [i.stop])
            else if (i.stop == "http_401" and v.self.provider == "codex") "Your ChatGPT sign-in has run out (401), so Codex could not think. Sign in again at https://unikon.dev/connections?sign_in=codex, then ask again."
            else if (i.stop == "http_402") "The model's provider has too little credit left for this turn (402). Switch the model (Codex runs on your ChatGPT plan), then ask again."
            else format("The model's turn ended: {} {}", [i.stop, i.text]),
        },
      },
      follow: [],
    }
  }
  // After two minutes in Backoff, the same model call again, with anything a person said meanwhile.
  pure def retry_turn_guard(v: View, i: NoInput, c: Ctx): bool = require(by_timer(c), "Only the backoff timer tries the model again.")
  pure def retry_turn_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, status: Thinking, why: "", pending: "", history: with_pending(v.self.history, v.self.pending) } },
    follow: [RunModule({ mod: "turn_runner", input: ask_model(v.self, with_pending(v.self.history, v.self.pending), false), paths: model_paths })],
  }
  // Failed or past its deadline: the provider may have answered, so nothing is retried (the destination is at most once).
  pure def turn_failed_guard(v: View, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only turn_runner's end ends a turn.")
  pure def turn_failed_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, status: Failed, why: "The model's call failed or ended unknown." } }, follow: [],
  }

  // ---- next_tool: the head call becomes a ToolCall, waiting on a person or run (or refused) by computer_door.
  pure def next_tool_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_intent(c), "The session steps its own tool calls."),
    require(v.self.queue_ids.length() > 0, "A call is queued."),
  }
  pure def next_tool_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uname = head_of(v.self.queue_names)
    val waits = v.self.tools.contains(uname) and v.self.approve.contains(uname)
    val place = if (waits) WaitingApproval else if (calls_unikon(v.self)) Connecting else Acting
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.put(child_id(v.id, head_of(v.self.queue_ids)), {
          status: if (waits) toolcall_record::Waiting else toolcall_record::Running,
          turn: v.self.asked_in, tool: uname, args: head_of(v.self.queue_args), exit_code: -1, output: "",
        }),
        self: { ...v.self, status: place },
      },
      follow:
        if (place == Acting) [RunModule({ mod: "computer_door", input: ask_computer(v.self), paths: exec_paths })]
        else if (place == Connecting) [RunModule({ mod: "unikon_door", input: ask_unikon(v.self), paths: unikon_paths })]
        else [],
    }
  }
  pure def approve_guard(v: View, i: CallIn, c: Ctx): bool = and {
    require(is_person(c), "A person approves a tool call."),
    require(i.call == head_of(v.self.queue_ids), "It is the call the session waits on."),
  }
  pure def approve_apply(v: View, i: CallIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    val place = if (calls_unikon(v.self)) Connecting else Acting
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, i.call), {
          ...v.toolcall_record_rows.get(child_id(v.id, i.call)), status: toolcall_record::Running,
        }),
        self: { ...v.self, status: place },
      },
      follow:
        if (place == Connecting) [RunModule({ mod: "unikon_door", input: ask_unikon(v.self), paths: unikon_paths })]
        else [RunModule({ mod: "computer_door", input: ask_computer(v.self), paths: exec_paths })],
    }
  }
  pure def deny_guard(v: View, i: CallIn, c: Ctx): bool = and {
    require(is_person(c), "A person denies a tool call."),
    require(i.call == head_of(v.self.queue_ids), "It is the call the session waits on."),
  }
  pure def deny_apply(v: View, i: CallIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    val said = "A person denied this call."
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, i.call), {
          ...v.toolcall_record_rows.get(child_id(v.id, i.call)), status: toolcall_record::Denied, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: i.call, model: "", tokens_in: 0, tokens_out: 0,
        }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(i.call, said)), pending: pending_after(v.self, place),
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(i.call, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(i.call, said)), true), paths: compact_paths })]
        else [],
    }
  }

  // ---- a call's end on the computer: its output is the tool's answer, and the loop goes on. The session's first call
  // on a sandbox makes its Computer (tool_done); every later call on it marks that Computer Ready (tool_done_again), since
  // a second put of the same child is refused as child_exists.
  pure def tool_done_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's answer ends a call."),
    require(v.self.queue_ids.length() > 0 and i.sandbox != "", "A call ran on a computer."),
    require(i.call == head_of(v.self.queue_ids), "The answer is to the call at the head, not one a stop ended."),
    require(v.self.computer != i.sandbox, "The call ran on a new computer."),
  }
  pure def tool_done_again_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's answer ends a call."),
    require(v.self.queue_ids.length() > 0 and i.sandbox != "", "A call ran on a computer."),
    require(i.call == head_of(v.self.queue_ids), "The answer is to the call at the head, not one a stop ended."),
    require(v.self.computer == i.sandbox, "The call ran on this session's computer."),
  }
  pure def tool_done_again_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    val said = format("exit {}
{}{}", [as_text(i.exit_code), i.stdout, i.stderr])
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Done, exit_code: i.exit_code, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: uid, model: "", tokens_in: 0, tokens_out: 0,
        }),
        computer_record_rows: v.computer_record_rows.set(child_id(v.id, i.sandbox), { status: computer_record::Ready, sandbox: i.sandbox }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(uid, said)), pending: pending_after(v.self, place), computer: i.sandbox, computer_paused: false,
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), true), paths: compact_paths })]
        else [],
    }
  }
  pure def tool_done_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    val said = format("exit {}
{}{}", [as_text(i.exit_code), i.stdout, i.stderr])
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Done, exit_code: i.exit_code, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: uid, model: "", tokens_in: 0, tokens_out: 0,
        }),
        computer_record_rows: v.computer_record_rows.put(child_id(v.id, i.sandbox), { status: computer_record::Ready, sandbox: i.sandbox }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(uid, said)), pending: pending_after(v.self, place), computer: i.sandbox, computer_paused: false,
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), true), paths: compact_paths })]
        else [],
    }
  }
  // A call the spec refused (no grant): computer_door answered its reason with no sandbox and no door call.
  pure def tool_refused_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's answer ends a call."),
    require(v.self.queue_ids.length() > 0, "A call is at the queue's head."),
    require(i.call == head_of(v.self.queue_ids), "The answer is to the call at the head, not one a stop ended."),
  }
  pure def tool_refused_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    val said = format("exit {}
{}{}", [as_text(i.exit_code), i.stdout, i.stderr])
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Denied, exit_code: i.exit_code, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: uid, model: "", tokens_in: 0, tokens_out: 0,
        }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(uid, said)), pending: pending_after(v.self, place),
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), true), paths: compact_paths })]
        else [],
    }
  }
  // ---- a unikon call's end: unikon_door answered the connector's text with no computer, and the loop goes on.
  pure def tool_answered_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only unikon_door's answer ends a unikon call."),
    require(v.self.queue_ids.length() > 0 and i.sandbox == "", "A unikon call ran with no computer."),
    require(i.call == head_of(v.self.queue_ids), "The answer is to the call at the head, not one a stop ended."),
  }
  pure def tool_answered_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    val said = format("exit {}
{}{}", [as_text(i.exit_code), i.stdout, i.stderr])
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Done, exit_code: i.exit_code, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: uid, model: "", tokens_in: 0, tokens_out: 0,
        }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(uid, said)), pending: pending_after(v.self, place),
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), true), paths: compact_paths })]
        else [],
    }
  }
  pure def tool_failed_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's end ends a call."),
    require(v.self.queue_ids.length() > 0, "A call is at the queue's head."),
  }
  pure def tool_failed_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    val uid = head_of(v.self.queue_ids)
    val said = "This call could not run: its computer or the UniKon connector did not start or answer."
    val place = after_call(v.self)
    {
      next: {
        ...v,
        toolcall_record_rows: v.toolcall_record_rows.set(child_id(v.id, uid), {
          ...v.toolcall_record_rows.get(child_id(v.id, uid)), status: toolcall_record::Failed, output: said,
        }),
        turn_record_rows: v.turn_record_rows.put(child_id(v.id, key_of(v.self.turns + 1)), {
          status: turn_record::Written, parent: key_of(v.self.turns), role: "tool", content: said, tool: uid, model: "", tokens_in: 0, tokens_out: 0,
        }),
        self: {
          ...v.self, status: place, steps: steps_after(v.self, place), why: why_after(place), turns: v.self.turns + 1,
          queue_ids: rest_of(v.self.queue_ids), queue_names: rest_of(v.self.queue_names), queue_args: rest_of(v.self.queue_args),
          history: history_after(v.self, place, tool_entry(uid, said)), pending: pending_after(v.self, place),
        },
      },
      follow:
        if (place == Calling) [Intent(DoNext_tool(Nothing))]
        else if (place == Thinking) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), false), paths: model_paths })]
        else if (place == Compacting) [RunModule({ mod: "turn_runner", input: ask_model(v.self, history_after(v.self, place, tool_entry(uid, said)), true), paths: compact_paths })]
        else [],
    }
  }

  // ---- the model can be swapped mid-session: the history is provider-neutral, so the next turn goes to the new one.
  pure def swap_model_guard(v: View, i: SwapIn, c: Ctx): bool = and {
    require(i.model != "", "A model is named."),
  }
  pure def swap_model_apply(v: View, i: SwapIn, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, provider: provider_name(i.provider), model: i.model } }, follow: [],
  }

  // ---- the computer's idle pause and the session's close
  pure def pause_computer_guard(v: View, i: NoInput, c: Ctx): bool = and {
    require(by_timer(c), "The idle timer pauses a computer."),
    require(v.self.computer != "" and not(v.self.computer_paused), "A running computer is there to pause."),
  }
  pure def pause_computer_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: v.self },
    follow: [RunModule({ mod: "computer_door", input: AskComputer({ op: "pause", sandbox: v.self.computer, paused: false, call: "", args: "", unikon: false }), paths: pause_paths })],
  }
  pure def computer_paused_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's answer pauses a computer."),
    require(i.exit_code == 0 and i.sandbox == v.self.computer and v.computer_record_rows.keys().contains(child_id(v.id, i.sandbox)), "This session's computer was suspended."),
  }
  pure def computer_paused_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      computer_record_rows: v.computer_record_rows.set(child_id(v.id, i.sandbox), { ...v.computer_record_rows.get(child_id(v.id, i.sandbox)), status: computer_record::Paused }),
      self: { ...v.self, computer_paused: true },
    },
    follow: [],
  }
  pure def close_guard(v: View, i: NoInput, c: Ctx): bool = true
  pure def close_apply(v: View, i: NoInput, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: { ...v, self: { ...v.self, status: Done } },
    follow: [RunModule({ mod: "computer_door", input: AskComputer({ op: "end", sandbox: v.self.computer, paused: false, call: "", args: "", unikon: false }), paths: end_paths })],
  }
  pure def computer_ended_guard(v: View, i: ComputerOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only computer_door's answer ends a computer."),
    require(i.sandbox != "" and v.computer_record_rows.keys().contains(child_id(v.id, i.sandbox)), "This session's computer was deleted."),
  }
  pure def computer_ended_apply(v: View, i: ComputerOut, c: Ctx): Move[View, Do, Msg, Ask] = {
    next: {
      ...v,
      computer_record_rows: v.computer_record_rows.set(child_id(v.id, i.sandbox), { ...v.computer_record_rows.get(child_id(v.id, i.sandbox)), status: computer_record::Ended }),
      self: { ...v.self, computer: "" },
    },
    follow: [],
  }
  // temper:generated begin
  // temper:generated end
}


module sector_record {
  import temper.* from "./temper"
  import clearance_record as clearance_record
  import instruction_record as instruction_record
  import session_record as session_record

  type SectorId = Id
  type Phase = Watching | Emergency
  type Plane = { x: int, y: int, alt: int, vx: int, vy: int, rate: int, squawk: int, gs: int, trk: int }
  type Cleared = {
    x: int, y: int, alt60: int, vx: int, vy: int, rate: int, target60: int, has_target: bool,
    t0: int, until: int, min_alt60: int, role: str,
  }
  type Row = {
    phase: Phase,
    picture_s: int,
    curfew: bool,
    picture_at: Time,
    planes: str -> Plane,
    alts: str -> int,
    rates: str -> int,
    squawk_of: str -> int,
    in_range: int,
    squawks: int,
    conflicts: int,
    sweeps: int,
    feed_holds: int,
    feed_failures: int,
    runway: int,
    holder: str,
    runway_sweep: int,
    runway_role: str,
    runway_priority: int,
    runway_in_emergency: bool,
    runway_clears: int,
    last_runway_clear_s: int,
    flights: str -> int,
    handoffs: int,
    airborne_handoffs: int,
    handoff_min_alt60: int,
    emergency_cs: str,
    declared: int,
    active: str -> Cleared,
    clr_until: str -> int,
    clr_floor: str -> int,
    clr_version: int,
    approved: int,
    refused: int,
    s1_verdict: str,
    s1_lead: int,
    s1_at: Time,
    triages: int,
    s1_failures: int,
    s2_turn: int,
    s2_runs: int,
    s2_idle_runs: int,
    s2_failures: int,
    s2_note: str,
    instructions: int,
    declined: int,
    app_session: Opt[session_record::SessionId],
    twr_session: Opt[session_record::SessionId],
    dep_session: Opt[session_record::SessionId],
    flow_session: Opt[session_record::SessionId],
  }

  type FeedIn = { sweep: int }
  type FeedOut = { ok: bool, picture_s: int, curfew: bool, planes: str -> Plane, alts: str -> int, rates: str -> int, squawk_of: str -> int, in_range: int, squawks: int, conflicts: int }
  type JevIn = { in_range: int, shown: int, squawks: int, conflicts: int, low: int, runway: int, emergency: bool }
  type JevOut = { ok: bool, choice: int, lead: int, status: int }
  type SepIn = {
    age_ms: Millis, picture_s: int, callsign: str, role: str, source: str, alt: int, hdg: int, spd: int,
    found: bool, own: Plane, others: str -> Plane, active: str -> Cleared,
    emergency: bool, emergency_cs: str, clr_version: int,
  }
  type SepOut = {
    ok: bool, approved: bool, callsign: str, role: str, source: str, why: str, conflict_with: str,
    alt: int, hdg: int, spd: int, priority: int, violations: int, steps: int, min_alt_ft: int, age_s: int,
    x: int, y: int, alt60: int, vx: int, vy: int, rate: int, target60: int, has_target: bool, t0: int,
    clr_version: int,
  }
  type InstructIn = { order: int, callsign: str, agent_role: str, runway: int }
  type VectorIn = { callsign: str, agent_role: str, alt: int, hdg: int, spd: int }
  type WireIn = { app_session: session_record::SessionId, twr_session: session_record::SessionId, dep_session: session_record::SessionId, flow_session: session_record::SessionId }
  type Msg = DoFile(clearance_record::FileIn) | DoLog(instruction_record::LogIn) | DoWake(session_record::AskIn)
  type Ask = AskFeed(FeedIn) | AskJev(JevIn) | AskSep(SepIn)

  pure val record: RecordDecl = { name: "Sector", status: "phase" }
  pure val initial: {
    curfew: bool,
    last_runway_clear_s: int,
    app_session: Opt[session_record::SessionId],
    twr_session: Opt[session_record::SessionId],
    dep_session: Opt[session_record::SessionId],
    flow_session: Opt[session_record::SessionId],
  } = {
    curfew: false,
    last_runway_clear_s: 0,
    app_session: None,
    twr_session: None,
    dep_session: None,
    flow_session: None,
  }
  pure val moves: List[MoveDecl[Phase]] = [
    { name: "open", from: FirstMove },
    { name: "sweep", from: Statuses([Watching, Emergency]) },
    { name: "swept", from: Statuses([Watching, Emergency]) },
    { name: "sweep_held", from: Statuses([Watching, Emergency]) },
    { name: "sweep_lost", from: Statuses([Watching, Emergency]) },
    { name: "triage", from: Statuses([Watching, Emergency]) },
    { name: "triaged", from: Statuses([Watching, Emergency]) },
    { name: "triage_weak", from: Statuses([Watching, Emergency]) },
    { name: "triage_lost", from: Statuses([Watching, Emergency]) },
    { name: "wire_agents", from: Statuses([Watching, Emergency]) },
    { name: "wake_agents", from: Statuses([Watching, Emergency]) },
    { name: "instruct", from: Statuses([Watching, Emergency]) },
    { name: "request_vector", from: Statuses([Watching, Emergency]) },
    { name: "init_wake_clock", from: Statuses([Watching, Emergency]) },
    { name: "vector_decided", from: Statuses([Watching, Emergency]) },
    { name: "vector_lost", from: Statuses([Watching, Emergency]) },
  ]
  pure val timers: List[TimerDecl] = [
    { name: "radar", fires: "sweep", when: WaitFor(seconds(15)) },
    { name: "jev", fires: "triage", when: WaitFor(seconds(60)) },
  ]
  pure val feed_paths: ModulePaths = { applied: ["swept", "sweep_held"], failed: ["sweep_lost"], unknown: ["sweep_lost"], refused: ["sweep_lost"] }
  pure val jev_paths: ModulePaths = { applied: ["triaged", "triage_weak"], failed: ["triage_lost"], unknown: ["triage_lost"], refused: ["triage_lost"] }
  pure val sep_paths: ModulePaths = { applied: ["vector_decided"], failed: ["vector_lost"], unknown: ["vector_lost"], refused: ["vector_lost"] }

  pure val marks: List[Mark] = [
    MoveSays({ move: "open", says: "Open the Sydney sector and start the radar, Jev and the four controllers." }),
    MoveSays({ move: "sweep", says: "The 15 s radar sweep asks the live ADS-B feed." }),
    MoveSays({ move: "swept", says: "A fresh ADS-B picture landed." }),
    MoveSays({ move: "sweep_held", says: "The feed answered with no newer picture." }),
    MoveSays({ move: "sweep_lost", says: "The feed did not answer." }),
    MoveSays({ move: "triage", says: "Jev triages the picture." }),
    MoveSays({ move: "triaged", says: "Jev answered." }),
    MoveSays({ move: "triage_weak", says: "Jev was unsure, so the sector fails safe to escalate." }),
    MoveSays({ move: "triage_lost", says: "Jev did not answer, so the sector fails safe to escalate." }),
    MoveSays({ move: "wire_agents", says: "Attach the four controller agent sessions (APP, TWR, DEP, EMG) to this sector." }),
    MoveSays({ move: "wake_agents", says: "Wake all four controller agent sessions immediately." }),
    MoveSays({ move: "instruct", says: "Give a runway, handoff or emergency instruction." }),
    MoveSays({ move: "request_vector", says: "Ask for a 4D altitude, heading or speed clearance." }),
    MoveSays({ move: "init_wake_clock", says: "Initialize the runway wake-turbulence clock on an existing sector." }),
    MoveSays({ move: "vector_decided", says: "System 0 decided a clearance." }),
    MoveSays({ move: "vector_lost", says: "System 0's check did not finish." }),
    StatusSays({ status: "Watching", says: "Watching" }),
    StatusSays({ status: "Emergency", says: "In emergency" }),
    FieldSays({ field: "picture_s", says: "Picture time" }),
    FieldSays({ field: "curfew", says: "Sydney curfew active (23:00-06:00 AEDT)" }),
    FieldSays({ field: "picture_at", says: "Picture landed at" }),
    FieldSays({ field: "planes", says: "Aircraft in the picture" }),
    FieldSays({ field: "alts", says: "Aircraft altitudes (ft)" }),
    FieldSays({ field: "rates", says: "Aircraft climb or descent rates (fpm)" }),
    FieldSays({ field: "squawk_of", says: "Aircraft squawk codes" }),
    FieldSays({ field: "in_range", says: "Airborne within 100 nm" }),
    FieldSays({ field: "squawks", says: "Emergency squawks" }),
    FieldSays({ field: "conflicts", says: "Proximity conflicts" }),
    FieldSays({ field: "sweeps", says: "Sweeps" }),
    FieldSays({ field: "feed_holds", says: "Sweeps with no newer picture" }),
    FieldSays({ field: "feed_failures", says: "Sweeps the feed missed" }),
    FieldSays({ field: "runway", says: "Runway occupied" }),
    FieldSays({ field: "holder", says: "Runway holder" }),
    FieldSays({ field: "runway_sweep", says: "Sweep the runway was cleared on" }),
    FieldSays({ field: "runway_role", says: "Last runway change by" }),
    FieldSays({ field: "runway_priority", says: "Runway holder's priority" }),
    FieldSays({ field: "runway_in_emergency", says: "Runway cleared during an emergency" }),
    FieldSays({ field: "runway_clears", says: "Runway clearances" }),
    FieldSays({ field: "last_runway_clear_s", says: "Time of last runway clearance" }),
    FieldSays({ field: "flights", says: "Flights under control" }),
    FieldSays({ field: "handoffs", says: "Handoffs" }),
    FieldSays({ field: "airborne_handoffs", says: "Approach to Tower handoffs" }),
    FieldSays({ field: "handoff_min_alt60", says: "Lowest altitude of the last handoff (ft x 60)" }),
    FieldSays({ field: "emergency_cs", says: "Emergency flight" }),
    FieldSays({ field: "declared", says: "Emergencies declared" }),
    FieldSays({ field: "active", says: "Active clearances" }),
    FieldSays({ field: "clr_until", says: "Active clearance ends at (picture s)" }),
    FieldSays({ field: "clr_floor", says: "Active clearance lowest altitude (ft x 60)" }),
    FieldSays({ field: "clr_version", says: "Clearance version" }),
    FieldSays({ field: "approved", says: "Clearances approved" }),
    FieldSays({ field: "refused", says: "Clearances refused" }),
    FieldSays({ field: "s1_verdict", says: "Jev's verdict" }),
    FieldSays({ field: "s1_lead", says: "Jev's lead (per mille)" }),
    FieldSays({ field: "s1_at", says: "Jev answered at" }),
    FieldSays({ field: "triages", says: "Triages" }),
    FieldSays({ field: "s1_failures", says: "Triages that failed safe" }),
    FieldSays({ field: "s2_turn", says: "Controller turn" }),
    FieldSays({ field: "s2_runs", says: "Controller turns" }),
    FieldSays({ field: "s2_idle_runs", says: "Turns with nothing to do" }),
    FieldSays({ field: "s2_failures", says: "Turns that did not finish" }),
    FieldSays({ field: "s2_note", says: "Last controller note" }),
    FieldSays({ field: "instructions", says: "Instructions approved" }),
    FieldSays({ field: "declined", says: "Instructions refused" }),
  ]

  pure val floor60: int = 180000
  pure val steps26: List[int] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

  pure def on_runway(p: int): bool = p == 3 or p == 4
  pure def lowest60(alt: int, rate: int): int =
    steps26.foldl(60 * alt, (acc, k) => smaller(acc, 60 * alt + rate * 15 * k))
  pure def owner_of(order: int): str =
    if (order == 2 or order == 3 or order == 11) "APP"
    else if (order == 4 or order == 5 or order == 10) "TWR"
    else if (order == 6 or order == 7) "DEP"
    else if (order == 8 or order == 9) "FLOW"
    else ""
  pure def priority_of(t: Row, cs: str): int = if (t.phase == Emergency and cs == t.emergency_cs) 100 else 0
  pure def tracked(t: Row, cs: str): bool = t.flights.keys().contains(cs)
  pure def phase_of(t: Row, cs: str): int = if (tracked(t, cs)) t.flights.get(cs) else 0
  pure def seen(t: Row, cs: str): bool = t.alts.keys().contains(cs)
  pure def alt_of(t: Row, cs: str): int = if (t.alts.keys().contains(cs)) t.alts.get(cs) else 0
  pure def rate_of(t: Row, cs: str): int = if (t.rates.keys().contains(cs)) t.rates.get(cs) else 0
  pure def squawk_at(t: Row, cs: str): int = if (t.squawk_of.keys().contains(cs)) t.squawk_of.get(cs) else 0
  pure def fresh(t: Row, c: Ctx): bool = t.sweeps > 0 and between(t.picture_at, c.now) <= seconds(90)

  pure def why_not(t: Row, order: int, cs: str, role: str, rwy: int, c: Ctx): str =
    if (owner_of(order) == "") "That is not an instruction this sector knows."
    else if (role != owner_of(order)) "That instruction belongs to another controller."
    else if (cs == "") "An instruction names a callsign."
    else if (order == 2 and tracked(t, cs)) "That flight is already under control."
    else if (order == 2 and not(seen(t, cs))) "Approach tracks only a flight in the live picture."
    else if (order == 3 and phase_of(t, cs) != 1) "Approach hands off only a flight it is tracking inbound."
    else if (order == 3 and not(fresh(t, c))) "The picture is older than 90 s."
    else if (order == 3 and not(seen(t, cs))) "The flight is not in the live picture."
    else if (order == 3 and lowest60(alt_of(t, cs), rate_of(t, cs)) < floor60) "The handoff would take the flight below 3,000 ft within the next 21 steps."
    else if (order == 4 and not(rwy == 34 or rwy == 7)) "Tower clears runway 34L or 07 only."
    else if (order == 4 and t.runway != 0) "The crossing runways are occupied; vacate first."
    else if (order == 4 and phase_of(t, cs) != 2) "Tower clears only a flight handed off to it or registered as a departure."
    else if (order == 4 and t.phase == Emergency and cs != t.emergency_cs) "A sector emergency holds the runways for the emergency flight."
    else if (order == 4 and t.curfew and priority_of(t, cs) < 100) "Sydney curfew (23:00-06:00 AEDT): only emergency flights may use the runways."
    else if (order == 4 and priority_of(t, cs) < 100 and t.last_runway_clear_s > 0 and t.picture_s - t.last_runway_clear_s < 120) "Wake-turbulence spacing requires at least 120 s between routine runway clearances."
    else if (order == 5 and t.runway == 0) "No runway is occupied."
    else if (order == 5 and cs != t.holder) "Only the runway holder is vacated."
    else if (order == 5 and t.sweeps <= t.runway_sweep) "No ADS-B sweep since the runway was cleared."
    else if (order == 5 and not(fresh(t, c))) "The picture is older than 90 s."
    else if (order == 5 and seen(t, cs) and alt_of(t, cs) < 3000) "The holder has not climbed out above 3,000 ft or left the picture."
    else if (order == 6 and phase_of(t, cs) != 5) "Departure accepts only a flight Tower handed off after vacating the runway."
    else if (order == 7 and phase_of(t, cs) != 6) "Departure completes only a flight it accepted."
    else if (order == 8 and t.phase == Emergency) "A sector emergency is already active."
    else if (order == 8 and not(seen(t, cs))) "The flight is not in the live picture."
    else if (order == 8 and squawk_at(t, cs) != 7700 and squawk_at(t, cs) != 7600 and squawk_at(t, cs) != 7500) "The flight is not squawking 7700, 7600, or 7500."
    else if (order == 9 and t.phase != Emergency) "No sector emergency is active."
    else if (order == 9 and cs != t.emergency_cs) "Only the emergency flight's emergency is resolved."
    else if (order == 9 and (squawk_at(t, cs) == 7700 or squawk_at(t, cs) == 7600 or squawk_at(t, cs) == 7500)) "The flight is still squawking an emergency code (7700, 7600, or 7500)."
    else if (order == 10 and tracked(t, cs)) "That flight is already under control."
    else if (order == 11 and phase_of(t, cs) != 1) "Approach drops only an inbound track."
    else if (order == 11 and seen(t, cs)) "The flight is still in the live picture."
    else ""

  pure def bump(agent: bool): int = if (agent) 1 else 0
  pure def command(t: Row, order: int, cs: str, role: str, rwy: int, c: Ctx, agent: bool, note: str, source: str): Move[Row, Do, Msg, Ask] = {
    next:
      if (why_not(t, order, cs, role, rwy, c) != "") { ...t, declined: t.declined + 1, s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note }
      else if (order == 2) { ...t, flights: t.flights.put(cs, 1), s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else if (order == 3) {
        ...t,
        flights: t.flights.put(cs, 2),
        handoffs: t.handoffs + 1,
        airborne_handoffs: t.airborne_handoffs + 1,
        handoff_min_alt60: lowest60(alt_of(t, cs), rate_of(t, cs)),
        s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1,
      }
      else if (order == 4) {
        ...t,
        runway: rwy,
        holder: cs,
        runway_sweep: t.sweeps,
        runway_role: role,
        runway_priority: priority_of(t, cs),
        runway_in_emergency: t.phase == Emergency,
        runway_clears: t.runway_clears + 1,
        last_runway_clear_s: t.picture_s,
        flights: t.flights.put(cs, if (rwy == 34) 3 else 4),
        s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1,
      }
      else if (order == 5) {
        ...t,
        runway: 0,
        holder: "",
        runway_role: role,
        runway_priority: 0,
        runway_in_emergency: false,
        flights: t.flights.put(cs, 5),
        handoffs: t.handoffs + 1,
        s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1,
      }
      else if (order == 6) { ...t, flights: t.flights.put(cs, 6), handoffs: t.handoffs + 1, s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else if (order == 7 or order == 11) { ...t, flights: t.flights.keys().exclude(Set(cs)).mapBy(k => t.flights.get(k)), s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else if (order == 8) { ...t, phase: Emergency, emergency_cs: cs, declared: t.declared + 1, s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else if (order == 9) { ...t, phase: Watching, emergency_cs: "", s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else if (order == 10) { ...t, flights: t.flights.put(cs, 2), s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note, instructions: t.instructions + 1 }
      else { ...t, declined: t.declined + 1, s2_runs: t.s2_runs + bump(agent), s2_note: if (agent) note else t.s2_note },
    follow: [
      Make({
        record: "Instruction",
        id: minted_id(c),
        msg: DoLog({
          ok: why_not(t, order, cs, role, rwy, c) == "",
          order: order, role: role, callsign: cs, runway: rwy, source: source,
          why: if (why_not(t, order, cs, role, rwy, c) == "") note else why_not(t, order, cs, role, rwy, c),
          role_ok: role == owner_of(order) and owner_of(order) != "",
          priority: priority_of(t, cs), during_emergency: t.phase == Emergency,
        }),
        paths: no_paths,
      }),
    ],
  }

  pure def live_key(t: Row, k: str): bool = t.clr_until.keys().contains(k) and t.clr_until.get(k) >= t.picture_s
  pure def low_key(t: Row, k: str): bool = alt_of(t, k) < 5000
  pure def floor_key(t: Row, k: str): bool = t.clr_floor.keys().contains(k) and t.clr_floor.get(k) >= floor60
  pure def live_ids(t: Row): Set[str] = t.active.keys().filter(k => live_key(t, k))
  pure def live_active(t: Row): str -> Cleared =
    live_ids(t).mapBy(k => t.active.get(k))
  pure def approves(t: Row, i: SepOut): bool =
    i.ok and i.approved and i.clr_version == t.clr_version and i.violations == 0 and i.steps == 21
      and i.min_alt_ft >= 3000 and i.age_s >= 0 and i.age_s <= 90
      and (t.phase != Emergency or (i.callsign == t.emergency_cs and i.priority >= 100))
  pure def why_decided(t: Row, i: SepOut): str =
    if (approves(t, i)) i.why
    else if (i.ok and i.approved and i.clr_version != t.clr_version) "Another clearance was approved during the check; ask again on the new picture."
    else if (i.ok and i.approved and t.phase == Emergency) "A sector emergency began during the check; only the emergency flight is cleared."
    else i.why

  pure def open_guard(i: NoInput, c: Ctx): bool = require(is_person(c) or is_agent(c), "A person or their agent opens the sector.")
  pure def open_apply(i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      phase: Watching,
      picture_s: 0,
      curfew: false,
      picture_at: c.now,
      planes: Map(),
      alts: Map(),
      rates: Map(),
      squawk_of: Map(),
      in_range: 0,
      squawks: 0,
      conflicts: 0,
      sweeps: 0,
      feed_holds: 0,
      feed_failures: 0,
      runway: 0,
      holder: "",
      runway_sweep: 0,
      runway_role: "TWR",
      runway_priority: 0,
      runway_in_emergency: false,
      runway_clears: 0,
      last_runway_clear_s: 0,
      flights: Map(),
      handoffs: 0,
      airborne_handoffs: 0,
      handoff_min_alt60: floor60,
      emergency_cs: "",
      declared: 0,
      active: Map(),
      clr_until: Map(),
      clr_floor: Map(),
      clr_version: 0,
      approved: 0,
      refused: 0,
      s1_verdict: "watch",
      s1_lead: 0,
      s1_at: c.now,
      triages: 0,
      s1_failures: 0,
      s2_turn: 0,
      s2_runs: 0,
      s2_idle_runs: 0,
      s2_failures: 0,
      s2_note: "",
      instructions: 0,
      declined: 0,
      app_session: None,
      twr_session: None,
      dep_session: None,
      flow_session: None,
    },
    follow: [
      RunModule({ mod: "feed", input: AskFeed({ sweep: 0 }), paths: feed_paths }),
      ArmTimer({ timer: "radar", input: DoSweep(Nothing) }),
      ArmTimer({ timer: "jev", input: DoTriage(Nothing) }),
    ],
  }

  pure def sweep_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_timer(c), "Only the radar timer sweeps.")
  pure def sweep_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: t,
    follow: [
      RunModule({ mod: "feed", input: AskFeed({ sweep: t.sweeps + 1 }), paths: feed_paths }),
      ArmTimer({ timer: "radar", input: DoSweep(Nothing) }),
    ],
  }

  pure def swept_guard(t: Row, i: FeedOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only the feed's answer lands a picture."),
    require(i.ok, "The feed's answer was not a picture."),
    require(i.picture_s > t.picture_s, "The picture time advances only with a newer feed picture."),
  }
  pure def swept_apply(t: Row, i: FeedOut, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      picture_s: i.picture_s,
      curfew: i.curfew,
      picture_at: c.now,
      planes: i.planes,
      alts: i.alts,
      rates: i.rates,
      squawk_of: i.squawk_of,
      in_range: i.in_range,
      squawks: i.squawks,
      conflicts: i.conflicts,
      sweeps: t.sweeps + 1,
      active: live_active(t),
      clr_until: live_ids(t).mapBy(k => t.clr_until.get(k)),
      clr_floor: live_ids(t).mapBy(k => t.clr_floor.get(k)),
    },
    follow: [],
  }
  pure def sweep_held_guard(t: Row, i: FeedOut, c: Ctx): bool = require(by_module_answer(c), "Only the feed's answer ends a sweep.")
  pure def sweep_held_apply(t: Row, i: FeedOut, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, feed_holds: t.feed_holds + 1 },
    follow: [],
  }
  pure def sweep_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only the feed's answer ends a sweep.")
  pure def sweep_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, feed_failures: t.feed_failures + 1 },
    follow: [],
  }

  pure def triage_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_timer(c), "Only Jev's timer triages.")
  pure def triage_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: t,
    follow: [
      RunModule({
        mod: "jev",
        input: AskJev({
          in_range: t.in_range, shown: t.planes.keys().size(), squawks: t.squawks, conflicts: t.conflicts,
          low: t.alts.keys().filter(k => low_key(t, k)).size(), runway: t.runway, emergency: t.phase == Emergency,
        }),
        paths: jev_paths,
      }),
      ArmTimer({ timer: "jev", input: DoTriage(Nothing) }),
    ],
  }
  pure def triaged_guard(t: Row, i: JevOut, c: Ctx): bool = and {
    require(by_module_answer(c), "Only Jev's answer triages."),
    require(i.ok and i.lead >= 150 and i.choice >= 0 and i.choice <= 2, "Jev's answer is clear enough to follow."),
  }
  pure def wake_prompt(role: str, t: Row): str =
    format("Sydney sector cycle {} (sweep {}, {} aircraft in range, S1 {}). Inspect the live sector via unikon, propose up to 2 role-appropriate {} actions through System 0, and report each verdict.", [
      as_text(t.s2_turn + 1), as_text(t.sweeps), as_text(t.in_range), t.s1_verdict, role,
    ])

  pure def wake_prompt_escalate(role: str, t: Row): str =
    format("Sydney sector cycle {} (sweep {}, {} aircraft in range, S1 escalate). Inspect the live sector via unikon, propose up to 2 role-appropriate {} actions through System 0, and report each verdict.", [
      as_text(t.s2_turn + 1), as_text(t.sweeps), as_text(t.in_range), role,
    ])

  pure def triaged_apply(t: Row, i: JevOut, c: Ctx): Move[Row, Do, Msg, Ask] = {
    val esc = i.choice == 2
    {
      next: {
        ...t,
        s1_verdict: if (esc) "escalate" else if (i.choice == 1) "watch" else "quiet",
        s1_lead: i.lead,
        s1_at: c.now,
        triages: t.triages + 1,
        s2_turn: t.s2_turn + 1,
        s2_runs: if (esc) t.s2_runs + 1 else t.s2_runs,
        s2_idle_runs: if (esc) t.s2_idle_runs else t.s2_idle_runs + 1,
        s2_note: if (esc) "System 1 escalated — waking APP, TWR, DEP, and EMG controller agents." else "System 1 did not escalate — the four controller agents stand by.",
      },
      follow: [
        SendToRecordIfAny({ to: if (esc) t.app_session else None, msg: DoWake({ text: wake_prompt_escalate("APP", t) }), paths: no_paths }),
        SendToRecordIfAny({ to: if (esc) t.twr_session else None, msg: DoWake({ text: wake_prompt_escalate("TWR", t) }), paths: no_paths }),
        SendToRecordIfAny({ to: if (esc) t.dep_session else None, msg: DoWake({ text: wake_prompt_escalate("DEP", t) }), paths: no_paths }),
        SendToRecordIfAny({ to: if (esc) t.flow_session else None, msg: DoWake({ text: wake_prompt_escalate("FLOW", t) }), paths: no_paths }),
      ],
    }
  }
  pure def triage_weak_guard(t: Row, i: JevOut, c: Ctx): bool = require(by_module_answer(c), "Only Jev's answer triages.")
  pure def triage_weak_apply(t: Row, i: JevOut, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      s1_verdict: "escalate",
      s1_lead: i.lead,
      s1_at: c.now,
      triages: t.triages + 1,
      s1_failures: t.s1_failures + 1,
      s2_turn: t.s2_turn + 1,
      s2_runs: t.s2_runs + 1,
      s2_note: "System 1 unsure — failing safe to escalate and waking APP, TWR, DEP, and EMG controller agents.",
    },
    follow: [
      SendToRecordIfAny({ to: t.app_session, msg: DoWake({ text: wake_prompt_escalate("APP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.twr_session, msg: DoWake({ text: wake_prompt_escalate("TWR", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.dep_session, msg: DoWake({ text: wake_prompt_escalate("DEP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.flow_session, msg: DoWake({ text: wake_prompt_escalate("FLOW", t) }), paths: no_paths }),
    ],
  }
  pure def triage_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only Jev's answer triages.")
  pure def triage_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      s1_verdict: "escalate",
      s1_lead: 0,
      s1_at: c.now,
      triages: t.triages + 1,
      s1_failures: t.s1_failures + 1,
      s2_turn: t.s2_turn + 1,
      s2_runs: t.s2_runs + 1,
      s2_note: "System 1 unavailable — failing safe to escalate and waking APP, TWR, DEP, and EMG controller agents.",
    },
    follow: [
      SendToRecordIfAny({ to: t.app_session, msg: DoWake({ text: wake_prompt_escalate("APP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.twr_session, msg: DoWake({ text: wake_prompt_escalate("TWR", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.dep_session, msg: DoWake({ text: wake_prompt_escalate("DEP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.flow_session, msg: DoWake({ text: wake_prompt_escalate("FLOW", t) }), paths: no_paths }),
    ],
  }
  pure def wire_agents_guard(t: Row, i: WireIn, c: Ctx): bool =
    require(is_person(c) or is_agent(c), "A person or their agent wires the four controller sessions.")
  pure def wire_agents_apply(t: Row, i: WireIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      app_session: Some(i.app_session),
      twr_session: Some(i.twr_session),
      dep_session: Some(i.dep_session),
      flow_session: Some(i.flow_session),
      s2_note: "Four controller agents (APP, TWR, DEP, EMG) wired to sector.",
    },
    follow: [],
  }
  pure def wake_agents_guard(t: Row, i: NoInput, c: Ctx): bool =
    require(is_person(c) or is_agent(c), "A person or their agent wakes the controller swarm.")
  pure def wake_agents_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      s2_turn: t.s2_turn + 1,
      s2_runs: t.s2_runs + 1,
      s2_note: "Controller swarm woken — APP, TWR, DEP, and EMG running live turns.",
    },
    follow: [
      SendToRecordIfAny({ to: t.app_session, msg: DoWake({ text: wake_prompt("APP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.twr_session, msg: DoWake({ text: wake_prompt("TWR", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.dep_session, msg: DoWake({ text: wake_prompt("DEP", t) }), paths: no_paths }),
      SendToRecordIfAny({ to: t.flow_session, msg: DoWake({ text: wake_prompt("FLOW", t) }), paths: no_paths }),
    ],
  }

  pure def instruct_guard(t: Row, i: InstructIn, c: Ctx): bool = and {
    require(by_request(c), "An instruction is asked for directly."),
    require(is_person(c) or is_agent(c) or is_anonymous(c), "A controller (a person, visitor or their agent) gives an instruction."),
  }
  pure def instruct_apply(t: Row, i: InstructIn, c: Ctx): Move[Row, Do, Msg, Ask] =
    command(t, i.order, i.callsign, i.agent_role, i.runway, c, false, "Approved by System 0.", "controller")

  pure def init_wake_clock_guard(t: Row, i: NoInput, c: Ctx): bool = and {
    require(by_request(c), "Only an explicit request initializes the wake clock."),
    require(is_person(c) or is_agent(c), "A person or their agent initializes the wake clock."),
  }
  pure def init_wake_clock_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, last_runway_clear_s: 0 },
    follow: [],
  }

  pure def request_vector_guard(t: Row, i: VectorIn, c: Ctx): bool = and {
    require(by_request(c), "A clearance is asked for directly."),
    require(is_person(c) or is_agent(c) or is_anonymous(c), "A controller (a person, visitor or their agent) asks for a clearance."),
  }
  pure def request_vector_apply(t: Row, i: VectorIn, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: t,
    follow: [
      RunModule({
        mod: "sepcheck",
        input: AskSep({
          age_ms: between(t.picture_at, c.now), picture_s: t.picture_s, callsign: i.callsign, role: i.agent_role, source: "controller",
          alt: i.alt, hdg: i.hdg, spd: i.spd,
          found: t.planes.keys().contains(i.callsign),
          own: if (t.planes.keys().contains(i.callsign)) t.planes.get(i.callsign) else { x: 0, y: 0, alt: 0, vx: 0, vy: 0, rate: 0, squawk: 0, gs: 0, trk: 0 },
          others: t.planes.keys().exclude(Set(i.callsign)).mapBy(k => t.planes.get(k)),
          active: live_active(t).keys().exclude(Set(i.callsign)).mapBy(k => t.active.get(k)),
          emergency: t.phase == Emergency, emergency_cs: t.emergency_cs, clr_version: t.clr_version,
        }),
        paths: sep_paths,
      }),
    ],
  }

  pure def vector_decided_guard(t: Row, i: SepOut, c: Ctx): bool = require(by_module_answer(c), "Only System 0's check decides a clearance.")
  pure def vector_decided_apply(t: Row, i: SepOut, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: {
      ...t,
      active: if (approves(t, i)) live_active(t).put(i.callsign, {
        x: i.x, y: i.y, alt60: i.alt60, vx: i.vx, vy: i.vy, rate: i.rate, target60: i.target60, has_target: i.has_target,
        t0: i.t0, until: i.t0 + 300, min_alt60: 60 * i.min_alt_ft, role: i.role,
      }) else t.active,
      clr_until: if (approves(t, i)) live_ids(t).mapBy(k => t.clr_until.get(k)).put(i.callsign, i.t0 + 300) else t.clr_until,
      clr_floor: if (approves(t, i)) live_ids(t).mapBy(k => t.clr_floor.get(k)).put(i.callsign, 60 * i.min_alt_ft) else t.clr_floor,
      clr_version: if (approves(t, i)) t.clr_version + 1 else t.clr_version,
      approved: if (approves(t, i)) t.approved + 1 else t.approved,
      refused: if (approves(t, i)) t.refused else t.refused + 1,
    },
    follow: [
      Make({
        record: "Clearance",
        id: minted_id(c),
        msg: DoFile({
          approved: approves(t, i), callsign: i.callsign, role: i.role, source: i.source,
          alt: i.alt, hdg: i.hdg, spd: i.spd, priority: i.priority, during_emergency: t.phase == Emergency,
          violations: i.violations, steps: i.steps, min_alt_ft: i.min_alt_ft, age_s: i.age_s,
          why: why_decided(t, i), conflict_with: i.conflict_with,
        }),
        paths: no_paths,
      }),
    ],
  }
  pure def vector_lost_guard(t: Row, i: NoInput, c: Ctx): bool = require(by_module_answer(c), "Only System 0's check ends a clearance.")
  pure def vector_lost_apply(t: Row, i: NoInput, c: Ctx): Move[Row, Do, Msg, Ask] = {
    next: { ...t, refused: t.refused + 1 },
    follow: [
      Make({
        record: "Clearance",
        id: minted_id(c),
        msg: DoFile({
          approved: false, callsign: "", role: "", source: "", alt: -1, hdg: -1, spd: -1, priority: 0,
          during_emergency: t.phase == Emergency, violations: 0, steps: 0, min_alt_ft: 0, age_s: 0,
          why: "System 0's separation check did not finish, so nothing was approved.", conflict_with: "",
        }),
        paths: no_paths,
      }),
    ],
  }

  val runway_is_one_slot: bool = rule(
    every(sector_record_rows, s => (s.runway == 0 or s.runway == 34 or s.runway == 7) and ((s.runway == 0) iff (s.holder == ""))),
    "The crossing runways 34L and 07/25 are one slot: free with no holder, or one runway with exactly one holder."
  )
  val no_two_flights_on_the_crossing_runways: bool = rule(
    every(sector_record_rows, s => s.flights.keys().forall(a => s.flights.keys().forall(b => a == b or not(on_runway(s.flights.get(a)) and on_runway(s.flights.get(b)))))),
    "No two flights ever hold runway 34L or 07/25 at the same time."
  )
  val runway_agrees_with_flights: bool = rule(
    every(sector_record_rows, s => s.flights.keys().forall(f =>
      ((s.flights.get(f) == 3) iff (s.runway == 34 and s.holder == f)) and ((s.flights.get(f) == 4) iff (s.runway == 7 and s.holder == f))
    )),
    "A flight is on 34L or 07 exactly when the sector's runway and holder say so."
  )
  val holder_is_a_flight: bool = rule(
    every(sector_record_rows, s => s.holder == "" or (s.flights.keys().contains(s.holder) and on_runway(s.flights.get(s.holder)))),
    "The runway holder is always a flight under control, on that runway."
  )
  val flight_phases_are_known: bool = rule(
    every(sector_record_rows, s => s.flights.keys().forall(f => s.flights.get(f) >= 1 and s.flights.get(f) <= 6)),
    "Every flight under control is in one of the six phases of its lifecycle."
  )
  val emergency_names_its_flight: bool = rule(
    every(sector_record_rows, s => (s.phase == Emergency) iff (s.emergency_cs != "")),
    "A sector emergency always names its flight, and only an emergency does."
  )
  val runway_in_emergency_is_priority: bool = rule(
    every(sector_record_rows, s => (s.runway != 0 and s.runway_in_emergency) implies s.runway_priority >= 100),
    "A runway cleared during an emergency is held by the priority flight."
  )
  val active_clearances_hold_the_floor: bool = rule(
    every(sector_record_rows, s => s.active.keys().forall(k => floor_key(s, k))),
    "Every active clearance stays at or above 3,000 ft at all its steps."
  )
  pure def tower_only_runway(before: Row, after_move: Row): bool = step_rule(
    (after_move.runway != before.runway or after_move.holder != before.holder) implies after_move.runway_role == "TWR",
    "Only Tower ever changes who holds the crossing runways."
  )
  pure def no_reassignment(before: Row, after_move: Row): bool = step_rule(
    (before.runway != 0 and after_move.runway != 0) implies (after_move.runway == before.runway and after_move.holder == before.holder),
    "An occupied runway is never given to another flight before it is vacated."
  )
  pure def vacate_needs_evidence(before: Row, after_move: Row): bool = step_rule(
    (before.runway != 0 and after_move.runway == 0) implies (
      after_move.sweeps > before.runway_sweep
        and (not(after_move.alts.keys().contains(before.holder)) or after_move.alts.get(before.holder) >= 3000)
    ),
    "A runway is vacated only on a newer ADS-B sweep showing its holder above 3,000 ft or gone from the picture."
  )
  pure def emergency_preempts_runway(before: Row, after_move: Row): bool = step_rule(
    (before.runway == 0 and after_move.runway != 0 and after_move.phase == Emergency) implies after_move.holder == after_move.emergency_cs,
    "During a sector emergency only the emergency flight is cleared onto the runways."
  )
  pure def airborne_handoff_floor(before: Row, after_move: Row): bool = step_rule(
    after_move.airborne_handoffs > before.airborne_handoffs implies after_move.handoff_min_alt60 >= floor60,
    "Every airborne handoff keeps the flight at or above 3,000 ft at every step."
  )
  pure def counters_never_fall(before: Row, after_move: Row): bool = step_rule(
    after_move.sweeps >= before.sweeps and after_move.handoffs >= before.handoffs and after_move.approved >= before.approved
      and after_move.refused >= before.refused and after_move.clr_version >= before.clr_version and after_move.picture_s >= before.picture_s
      and after_move.runway_clears >= before.runway_clears and after_move.triages >= before.triages,
    "Sweep, handoff, clearance and triage counters and the picture time never go back."
  )
  pure def picture_moves_only_on_a_sweep(before: Row, after_move: Row): bool = step_rule(
    after_move.picture_s != before.picture_s implies after_move.sweeps == before.sweeps + 1,
    "The picture time advances only on a real feed sweep."
  )

  pure def emergency_not_resolved_while_squawking_7600_7500(before: Row, after_move: Row): bool = step_rule(
    (before.phase == Emergency and after_move.phase != Emergency and before.squawk_of.keys().contains(before.emergency_cs)) implies (
      before.squawk_of.get(before.emergency_cs) != 7700
        and before.squawk_of.get(before.emergency_cs) != 7600
        and before.squawk_of.get(before.emergency_cs) != 7500
    ),
    "An emergency cannot be resolved while the aircraft still squawks 7700, 7600 (comms failure), or 7500 (hijack)."
  )

  pure def no_routine_runway_during_sydney_curfew(before: Row, after_move: Row): bool = step_rule(
    (before.runway == 0 and after_move.runway != 0 and before.curfew) implies after_move.runway_priority >= 100,
    "During Sydney's 23:00-06:00 AEDT curfew, only an emergency flight may be cleared onto a runway."
  )

  pure def heavy_departure_120s_runway_spacing(before: Row, after_move: Row): bool = step_rule(
    (before.runway == 0 and after_move.runway != 0 and after_move.runway_priority < 100 and before.last_runway_clear_s > 0) implies (
      before.picture_s - before.last_runway_clear_s >= 120
    ),
    "Routine runway clearances maintain at least 120 s wake-turbulence spacing after the previous runway operation."
  )
  // temper:generated begin
  // temper:generated end
}



module syd_atc {
  import temper.* from "./temper"
  import clearance_record as clearance_record
  import instruction_record as instruction_record
  import sector_record as sector_record
  import turn_record as turn_record
  import toolcall_record as toolcall_record
  import computer_record as computer_record
  import agent_record as agent_record
  import session_record as session_record

  type Plane = { x: int, y: int, alt: int, vx: int, vy: int, rate: int, squawk: int, gs: int, trk: int }
  type Cleared = {
    x: int, y: int, alt60: int, vx: int, vy: int, rate: int, target60: int, has_target: bool,
    t0: int, until: int, min_alt60: int, role: str,
  }
  type FeedIn = { sweep: int }
  type FeedOut = { ok: bool, picture_s: int, curfew: bool, planes: str -> Plane, alts: str -> int, rates: str -> int, squawk_of: str -> int, in_range: int, squawks: int, conflicts: int }
  type JevIn = { in_range: int, shown: int, squawks: int, conflicts: int, low: int, runway: int, emergency: bool }
  type JevOut = { ok: bool, choice: int, lead: int, status: int }
  type SepIn = {
    age_ms: Millis, picture_s: int, callsign: str, role: str, source: str, alt: int, hdg: int, spd: int,
    found: bool, own: Plane, others: str -> Plane, active: str -> Cleared,
    emergency: bool, emergency_cs: str, clr_version: int,
  }
  type SepOut = {
    ok: bool, approved: bool, callsign: str, role: str, source: str, why: str, conflict_with: str,
    alt: int, hdg: int, spd: int, priority: int, violations: int, steps: int, min_alt_ft: int, age_s: int,
    x: int, y: int, alt60: int, vx: int, vy: int, rate: int, target60: int, has_target: bool, t0: int,
    clr_version: int,
  }
  type Entry = { role: str, content: str, call_id: str, call_ids: List[str], call_names: List[str], call_args: List[str] }
  type TurnIn = { provider: str, model: str, soul: str, max_tokens: int, computer: bool, unikon: bool, compact: bool, history: List[Entry], epoch: int, computer_up: bool }
  type TurnOut = { message: str, stop: str, text: str, call_ids: List[str], call_names: List[str], call_args: List[str], tokens_in: int, tokens_out: int, tokens_cached: int, epoch: int, kept: List[Entry] }
  type ComputerIn = { op: str, sandbox: str, paused: bool, call: str, args: str, unikon: bool }
  type ComputerOut = { sandbox: str, exit_code: int, stdout: str, stderr: str, call: str }
  type UnikonIn = { call: str, args: str, sandbox: str, paused: bool }

  pure val doors: List[DoorDecl] = [
    DestinationDoor({
      name: "adsb", deadline: seconds(20), honours_keys: false, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      reach: ReachEndpoint({ scheme: SecureHttp, host: "opendata.adsb.fi", port: 443, path_prefix: "/api/v2/", streamed: None }),
      middleware: None, params: [], keys: [],
    }),
    DestinationDoor({
      name: "jev", deadline: seconds(30), honours_keys: true, may_carry_personal_data: false,
      keeps_keys_for: None, status_query: None, at_most_once: false,
      reach: ReachEndpoint({ scheme: SecureHttp, host: "api.typesafe.ai", port: 443, path_prefix: "/v1/", streamed: None }),
      middleware: Some("bearer"),
      params: [{ name: "header", value: "authorization" }, { name: "prefix", value: "Bearer " }],
      keys: ["jev_key"],
    }),
    KeyDoor({ name: "jev_key" }),
    DestinationDoor({ name: "openai", deadline: seconds(300), honours_keys: false, may_carry_personal_data: true, keeps_keys_for: None, status_query: None, at_most_once: true, reach: ReachEndpoint({ scheme: SecureHttp, host: "api.openai.com", port: 443, path_prefix: "/v1/", streamed: None }), middleware: Some("door_sign"), params: [{ name: "header", value: "authorization" }, { name: "prefix", value: "Bearer " }, { name: "header_key", value: "codex_api_key" }], keys: ["codex_api_key"] }),
    DestinationDoor({ name: "anthropic", deadline: seconds(300), honours_keys: false, may_carry_personal_data: true, keeps_keys_for: None, status_query: None, at_most_once: true, reach: ReachEndpoint({ scheme: SecureHttp, host: "api.anthropic.com", port: 443, path_prefix: "/v1/", streamed: None }), middleware: Some("door_sign"), params: [{ name: "header", value: "x-api-key" }, { name: "prefix", value: "" }, { name: "header_key", value: "anthropic_api_key" }], keys: ["anthropic_api_key"] }),
    DestinationDoor({ name: "tensorlake", deadline: seconds(90), honours_keys: true, may_carry_personal_data: false, keeps_keys_for: None, status_query: None, at_most_once: false, reach: ReachEndpoint({ scheme: SecureHttp, host: "api.tensorlake.ai", port: 443, path_prefix: "/", streamed: None }), middleware: Some("door_sign"), params: [{ name: "header", value: "authorization" }, { name: "prefix", value: "Bearer " }, { name: "header_key", value: "tensorlake_key" }], keys: ["tensorlake_key"] }),
    DestinationDoor({ name: "tensorlake_process", deadline: seconds(180), honours_keys: true, may_carry_personal_data: true, keeps_keys_for: None, status_query: None, at_most_once: true, reach: ReachEndpoint({ scheme: SecureHttp, host: "sandbox.tensorlake.ai", port: 443, path_prefix: "/api/v1/", streamed: None }), middleware: Some("door_sign"), params: [{ name: "header", value: "authorization" }, { name: "prefix", value: "Bearer " }, { name: "header_key", value: "tensorlake_process_key" }], keys: ["tensorlake_process_key"] }),
    DestinationDoor({ name: "unikon", deadline: seconds(300), honours_keys: false, may_carry_personal_data: true, keeps_keys_for: None, status_query: None, at_most_once: true, reach: ReachEndpoint({ scheme: SecureHttp, host: "unikon.dev", port: 443, path_prefix: "/", streamed: None }), middleware: Some("door_sign"), params: [{ name: "header", value: "authorization" }, { name: "prefix", value: "Bearer " }, { name: "header_key", value: "unikon_mcp_token" }], keys: ["unikon_mcp_token"] }),
    KeyDoor({ name: "codex_api_key" }),
    KeyDoor({ name: "anthropic_api_key" }),
    KeyDoor({ name: "tensorlake_key" }),
    KeyDoor({ name: "tensorlake_process_key" }),
    KeyDoor({ name: "unikon_mcp_token" }),
    DestinationDoor({ name: "chatgpt", deadline: seconds(300), honours_keys: false, may_carry_personal_data: true, keeps_keys_for: None, status_query: None, at_most_once: true, reach: ReachEndpoint({ scheme: SecureHttp, host: "chatgpt.com", port: 443, path_prefix: "/backend-api/codex/", streamed: None }), middleware: Some("door_auth"), params: [{ name: "login", value: "codex_auth_json" }], keys: ["codex_auth_json"] }),
    KeyDoor({ name: "codex_auth_json" }),
  ]
  pure val modules: List[ModuleDecl] = [
    { name: "feed", source_hash: "@feed.rs", form: CallingModule(["adsb"]), input: "FeedIn", answer: "FeedOut", constraints: [] },
    { name: "jev", source_hash: "@jev.rs", form: CallingModule(["jev"]), input: "JevIn", answer: "JevOut", constraints: [] },
    { name: "sepcheck", source_hash: "@sepcheck.rs", form: PureModule, input: "SepIn", answer: "SepOut", constraints: [] },
    { name: "bearer", source_hash: "@bearer.rs", form: SigningModule, input: "", answer: "", constraints: [] },
    { name: "turn_runner", source_hash: "@turn_runner.rs", form: CallingModule(["openai", "anthropic", "chatgpt", "unikon"]), input: "TurnIn", answer: "TurnOut", constraints: [] },
    { name: "computer_door", source_hash: "@computer_door.rs", form: CallingModule(["tensorlake", "tensorlake_process"]), input: "ComputerIn", answer: "ComputerOut", constraints: [] },
    { name: "unikon_door", source_hash: "@unikon_door.rs", form: CallingModule(["unikon", "tensorlake_process", "tensorlake"]), input: "UnikonIn", answer: "ComputerOut", constraints: [] },
    { name: "door_sign", source_hash: "@door_sign.rs", form: SigningModule, input: "", answer: "", constraints: [] },
    { name: "door_auth", source_hash: "@door_auth.rs", form: SigningModule, input: "", answer: "", constraints: [] },
  ]
  pure val roles: List[str] = ["owner", "member"]
  pure val statements: List[Statement] = [
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppPropose), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppDeploy), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppGiveGrant), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppTakeGrant), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ChangesOfApp(AppWriteVaultKey), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOfApp(AppEventStream), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOfApp(AppEventStream), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOfApp(AppEventStream), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOfApp(AppEventStream), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Sector", moves: ["open", "instruct", "request_vector", "init_wake_clock"] }), when: Always },
    { decide: Permit, who: HasRole("member"), what: MovesOf({ record: "Sector", moves: ["open", "instruct", "request_vector"] }), when: Always },
    { decide: Permit, who: CallerPerson, what: MovesOf({ record: "Sector", moves: ["instruct", "request_vector"] }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: MovesOf({ record: "Sector", moves: ["instruct", "request_vector", "vector_decided", "vector_lost"] }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: MovesOf({ record: "Clearance", moves: ["file"] }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: MovesOf({ record: "Instruction", moves: ["log"] }), when: Always },
    { decide: Permit, who: CallerAgent, what: MovesOf({ record: "Sector", moves: ["open", "instruct", "request_vector", "init_wake_clock"] }), when: Always },
    { decide: Permit, who: CallerPerson, what: MovesOf({ record: "Sector", moves: [
      "sweep", "swept", "sweep_held", "sweep_lost", "triage", "triaged", "triage_weak", "triage_lost",
      "vector_decided", "vector_lost",
    ] }), when: Always },
    { decide: Permit, who: CallerAgent, what: MovesOf({ record: "Sector", moves: [
      "sweep", "swept", "sweep_held", "sweep_lost", "triage", "triaged", "triage_weak", "triage_lost",
      "vector_decided", "vector_lost",
    ] }), when: Always },
    { decide: Permit, who: CallerPerson, what: MovesOf({ record: "Clearance", moves: ["file"] }), when: Always },
    { decide: Permit, who: CallerAgent, what: MovesOf({ record: "Clearance", moves: ["file", "read_back"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Clearance", moves: ["read_back"] }), when: Always },
    { decide: Permit, who: CallerPerson, what: MovesOf({ record: "Instruction", moves: ["log"] }), when: Always },
    { decide: Permit, who: CallerAgent, what: MovesOf({ record: "Instruction", moves: ["log"] }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Sector", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Clearance", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Instruction", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Sector", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Sector", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Clearance", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Clearance", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Instruction", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Instruction", fields: AllFields }), when: Always },
        { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Sector", moves: ["wire_agents", "wake_agents"] }), when: Always },
    { decide: Permit, who: HasRole("member"), what: MovesOf({ record: "Sector", moves: ["wire_agents", "wake_agents"] }), when: Always },
    { decide: Permit, who: CallerAgent, what: MovesOf({ record: "Sector", moves: ["wire_agents", "wake_agents"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: MovesOf({ record: "Agent", moves: ["create", "revise", "start_session", "pause", "resume"] }), when: Always },
    { decide: Permit, who: HasRole("member"), what: MovesOf({ record: "Agent", moves: ["create", "revise", "start_session", "pause", "resume"] }), when: Always },
    {
      decide: Permit, who: HasRole("owner"),
      what: MovesOf({ record: "Session", moves: [
        "schedule_briefing", "stop_briefing", "morning", "begin", "kickoff", "retry_turn",
        "open", "ask", "wake", "answered_tools", "answered", "compacted", "turn_refused", "turn_failed", "next_tool", "tool_done", "tool_done_again", "tool_refused",
        "tool_failed", "tool_answered", "approve", "deny", "swap_model", "pause_computer", "computer_paused", "close", "computer_ended",
        "steer", "stop", "stop_call", "stalled", "stalled_call", "delete",
      ] }),
      when: Always,
    },
    {
      decide: Permit, who: HasRole("member"),
      what: MovesOf({ record: "Session", moves: [
        "schedule_briefing", "stop_briefing", "morning", "begin", "kickoff", "retry_turn",
        "open", "ask", "wake", "answered_tools", "answered", "compacted", "turn_refused", "turn_failed", "next_tool", "tool_done", "tool_done_again", "tool_refused",
        "tool_failed", "tool_answered", "approve", "deny", "swap_model", "pause_computer", "computer_paused", "close", "computer_ended",
        "steer", "stop", "stop_call", "stalled", "stalled_call", "delete",
      ] }),
      when: Always,
    },
    { decide: Permit, who: CallerApp, what: MovesOf({ record: "Session", moves: [
      "wake", "answered_tools", "answered", "compacted", "turn_refused", "turn_failed",
      "next_tool", "tool_done", "tool_done_again", "tool_refused", "tool_failed", "tool_answered",
      "retry_turn", "begin", "kickoff", "pause_computer", "computer_paused", "stalled", "stalled_call",
    ] }), when: Always },
    { decide: Forbid, who: CallerAgent, what: MovesOf({ record: "Session", moves: ["approve", "deny"] }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Agent", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOf({ record: "Agent", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Session", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOf({ record: "Session", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Turn", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOf({ record: "Turn", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "ToolCall", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOf({ record: "ToolCall", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("owner"), what: ReadsOf({ record: "Computer", fields: AllFields }), when: Always },
    { decide: Permit, who: HasRole("member"), what: ReadsOf({ record: "Computer", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Agent", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Agent", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Agent", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Session", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Session", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Session", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "Turn", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "Turn", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "Turn", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerPerson, what: ReadsOf({ record: "ToolCall", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAgent, what: ReadsOf({ record: "ToolCall", fields: AllFields }), when: Always },
    { decide: Permit, who: CallerAnonymous, what: ReadsOf({ record: "ToolCall", fields: AllFields }), when: Always },
  ]
  // temper:generated begin
  // temper:generated end
}
