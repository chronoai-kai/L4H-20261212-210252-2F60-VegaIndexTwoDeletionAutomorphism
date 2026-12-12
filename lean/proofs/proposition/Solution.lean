import Target

private theorem vega_cases {P : VegaVertex 2 → Prop}
    (hr0 : P (.red 0)) (hr1 : P (.red 1))
    (hb0 : P (.blue 0)) (hb1 : P (.blue 1))
    (hg0 : P (.green 0))
    (hxr : P (.cycleX .red)) (hxb : P (.cycleX .blue)) (hxg : P (.cycleX .green))
    (hyr : P (.cycleY .red)) (hyb : P (.cycleY .blue)) (hyg : P (.cycleY .green))
    (hx : P .apexX) (hy : P .apexY) (v : VegaVertex 2) : P v := by
  cases v with
  | red j => fin_cases j <;> assumption
  | blue j => fin_cases j <;> assumption
  | green j => fin_cases j; exact hg0
  | cycleX c => cases c <;> assumption
  | cycleY c => cases c <;> assumption
  | apexX => exact hx
  | apexY => exact hy

private theorem vega_permutation_order_four (v : VegaVertex 2) :
    VegaIndexTwoPermutation (VegaIndexTwoPermutation
      (VegaIndexTwoPermutation (VegaIndexTwoPermutation v))) = v := by
  induction v using vega_cases <;> rfl

private theorem vega_preserves_edges (u v : VegaVertex 2) :
    VegaAdj false false (VegaIndexTwoPermutation u) (VegaIndexTwoPermutation v) ↔
      VegaAdj false false u v := by
  induction u using vega_cases <;> induction v using vega_cases <;>
    simp [VegaAdj, VegaAllowed, VegaForward, VegaIndexTwoPermutation]

theorem wishpool_solution : wishpool_target_prop := by
  have leftInverse : Function.LeftInverse
      (fun v => VegaIndexTwoPermutation (VegaIndexTwoPermutation (VegaIndexTwoPermutation v)))
      VegaIndexTwoPermutation := vega_permutation_order_four
  have rightInverse : Function.RightInverse
      (fun v => VegaIndexTwoPermutation (VegaIndexTwoPermutation (VegaIndexTwoPermutation v)))
      VegaIndexTwoPermutation := vega_permutation_order_four
  exact ⟨⟨leftInverse.injective, rightInverse.surjective⟩, rfl, vega_preserves_edges⟩
