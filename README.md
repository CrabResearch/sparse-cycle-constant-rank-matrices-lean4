# sparse-cycle-constant-rank-matrices-lean4

Lean 4 (`v4.34.1`) formalization for *Algebraic cycles and constant-rank matrices* (Concept DOI `10.5281/zenodo.25714749`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), `CrabResearch/hodge-cycles-shared-lean4` (`140f7a5df806b6453377e95ed0406ebf7a92ba36`), `CrabResearch/cm-orbit-small-hodge-lean4` (`f2d66377a215e6b622de2a73302532b13c8af992`), `CrabResearch/schoen-cup-weil-ranks-lean4` (`40a4613873b24d9b658a774944c0ab0392253bfb`), `CrabResearch/arithmetic-specialization-ranks-lean4` (`c6a06fe084a3214647621dfdb480d55dce7f7814`).
- **Verify root**: `SparseCycleMatrices.VerifyRoot`
- **Audited endpoints** (`SparseCycleMatrices/AxiomAudit.lean`):
  - `Proofs.SparseCycleMatrices.SM_ASM.paperJ_foundations_and_main`
  - `Proofs.SparseCycleMatrices.SM_ASM.paperJ_finite_and_prym`
  - `Proofs.SparseCycleMatrices.SM_ASM.paperJ_arith_and_ranktest`
  - `Proofs.SparseCycleMatrices.SM_ASM.paperJ_elliptic_scale`
  - `Proofs.SparseCycleMatrices.SM_ASM.paperJ_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
