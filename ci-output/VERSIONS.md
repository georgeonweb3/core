# Charon + Aeneas run record (issue #61 rework)
charon release tag: nightly-2026.12.05
aeneas release tag: nightly-2026.12.07-7d2dc39
rust toolchain: nightly-2026-11-25
emission.rs sha256: b6216aff0345d30ce9b0e2ed4607d3049fc2b4b064d5cbec07437559b3979bc3
commands: charon cargo --preset=aeneas --dest-file=emission-<charon-tag>.llbc ; aeneas -backend lean <llbc> -dest build/aeneas-output
