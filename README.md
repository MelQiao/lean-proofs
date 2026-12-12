# Lean proofs

Each proof has its own Lake project. From the project directory on Linux
with bubblewrap installed, run `lake exe cache get`, `lake build` and
`lake comparator`. The statement in `Challenge.lean` deliberately leaves
the target open. The same declaration in `Solution.lean` contains its proof.
See `formalization.yaml` for sources, scope, automation and review.
