module

public section

namespace VirSlicePrettyM

/-- One exact operation observed at the `Std.Format.MonadPrettyFormat` boundary. -/
structure PrettyEvent where
  /-- `0`: output, `1`: newline, `2`: start tag, `3`: end tags. -/
  kind : Nat
  /-- Output payload; empty for the three numeric event kinds. -/
  text : String
  /-- Indent, tag, or count payload; zero for output events. -/
  value : Nat
  deriving BEq, Repr

/-- Raw styled result. `eventsRev` is the reverse chronological event stream. -/
structure PrettyTrace where
  text : String
  eventsRev : List PrettyEvent
  deriving BEq, Repr

private structure RenderState where
  out : String := ""
  eventsRev : List PrettyEvent := []
  column : Nat := 0

private abbrev RenderM (α : Type) := RenderState → α × RenderState

@[reducible] private def renderMonad : Monad RenderM where
  pure value := fun raw => (value, raw)
  bind action next := fun raw =>
    let (value, raw) := action raw
    next value raw

@[reducible] private def renderPretty : Std.Format.MonadPrettyFormat RenderM where
  pushOutput string := fun state =>
    ((), {
      out := String.Internal.append state.out string
      eventsRev :=
        ({ kind := 0, text := string, value := 0 } : PrettyEvent) ::
          state.eventsRev
      column := state.column + String.Internal.length string })
  pushNewline indent := fun state =>
    ((), {
      out := String.Internal.append state.out
        (String.Internal.pushn "\n" ' ' indent)
      eventsRev :=
        ({ kind := 1, text := "", value := indent } : PrettyEvent) ::
          state.eventsRev
      column := indent })
  currColumn := fun state => (state.column, state)
  startTag tag := fun state =>
    ((), {
      state with eventsRev :=
        ({ kind := 2, text := "", value := tag } : PrettyEvent) ::
          state.eventsRev })
  endTags count := fun state =>
    ((), {
      state with eventsRev :=
        ({ kind := 3, text := "", value := count } : PrettyEvent) ::
          state.eventsRev })

/--
Styled `Std.Format.prettyM` trace entry matching
`Fir.Wasm.Emit.SourceFixture.prettyFormatTraceRaw`.
-/
def prettyFormatTraceRaw
    (format : Std.Format) (width indent column : Nat) : PrettyTrace :=
  let action : RenderM Unit :=
    @Std.Format.prettyM RenderM format width indent renderMonad renderPretty
  let result := (action { column }).2
  { text := result.out, eventsRev := result.eventsRev }

end VirSlicePrettyM
