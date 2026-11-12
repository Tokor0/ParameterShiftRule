# hx-lsp with the backslash abbreviations made reachable by their backslash.
#
# Lean's unicode abbreviations are a VS Code client-side feature; in Helix they
# come through as ordinary LSP completions served by hx-lsp from
# helix/snippets/lean.json. Three things in upstream hx-lsp and Helix stop that
# from working the way Lean users expect -- `\to` typed straight out, filtered
# by the abbreviation, replaced whole:
#
#   * hx-lsp's `is_field` rejects any completion whose prefix is preceded by
#     punctuation, on the theory that you are typing a field access. A
#     backslash is punctuation (category Po), so `\to` got no snippets at all
#     -- and neither did `(to` or `:to`, which is why the abbreviation had to
#     be entered after a space.
#
#   * Helix only auto-triggers completion on word characters, and a backslash
#     is not one. hx-lsp advertised no trigger characters, so typing `\` did
#     nothing.
#
#   * The snippet items carried no text edit, so Helix replaced only the word
#     characters before the cursor: accepting `\to` would have left `\→`.
#
# The patch adds a `\` trigger character, treats a `\`-prefixed abbreviation as
# the word to match rather than a field access, and sends a text edit spanning
# the backslash. The responses for an abbreviation are marked incomplete so
# Helix re-asks on each keystroke and the edit range stays current.
#
# Upstream: https://github.com/erasin/hx-lsp
{ hx-lsp }:

hx-lsp.overrideAttrs (old: {
  patches = (old.patches or [ ]) ++ [ ./hx-lsp-backslash-abbreviations.patch ];
})
