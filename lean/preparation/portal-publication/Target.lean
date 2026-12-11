import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), ∀ [Fact (Nat.Prime d)],
    let Vertex := ZMod d × ZMod d × ZMod d
    let bobOutcome : Vertex → ZMod d := fun v => -(v.1 * v.2.1) - v.2.2
    let adjacent : Vertex → Vertex → Prop := fun u v =>
      (u.1 = v.1 ∧ u.2.2 ≠ v.2.2) ∨
        (u.2.1 = v.2.1 ∧ bobOutcome u ≠ bobOutcome v)
    IsGreatest
      {t : ℝ | ∃ X : Vertex → Vertex → ℝ,
        (∀ u v, X u v = X v u) ∧
        (∀ z : Vertex → ℝ, 0 ≤ Finset.univ.sum (fun u =>
          Finset.univ.sum (fun v => z u * X u v * z v))) ∧
        Finset.univ.sum (fun u => X u u) = 1 ∧
        (∀ u v, adjacent u v → X u v = 0) ∧
        t = Finset.univ.sum (fun u => Finset.univ.sum (fun v => X u v))}
      ((d : ℝ) * ((d : ℝ) + Real.sqrt (d : ℝ)) / 2)
