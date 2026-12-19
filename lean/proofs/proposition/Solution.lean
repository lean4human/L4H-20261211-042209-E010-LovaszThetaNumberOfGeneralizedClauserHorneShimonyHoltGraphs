import Mathlib
import Target

open Finset Complex Matrix

noncomputable def om (d : ℕ) [NeZero d] (m : ZMod d) : ℂ := ZMod.stdAddChar m

lemma om_add (d : ℕ) [NeZero d] (a b : ZMod d) : om d (a + b) = om d a * om d b := AddChar.map_add_eq_mul _ _ _
lemma om_zero (d : ℕ) [NeZero d] : om d 0 = 1 := AddChar.map_zero_eq_one _
lemma om_norm (d : ℕ) [NeZero d] (a : ZMod d) : ‖om d a‖ = 1 := by simp [om]
lemma om_ne_zero (d : ℕ) [NeZero d] (a : ZMod d) : om d a ≠ 0 := by
  intro h; have := om_norm d a; rw [h] at this; simp at this
lemma star_om (d : ℕ) [NeZero d] (a : ZMod d) : star (om d a) = om d (-a) := by
  unfold om
  rw [AddChar.map_neg_eq_inv]
  have h1 : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by simp
  rw [Complex.star_def, ← Complex.inv_eq_conj h1]
lemma om_mul_star (d : ℕ) [NeZero d] (a : ZMod d) : om d a * star (om d a) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, om_norm]; simp

lemma sum_om (d : ℕ) [NeZero d] (m : ZMod d) : ∑ k : ZMod d, om d (k * m) = if m = 0 then (d : ℂ) else 0 := by
  have := AddChar.sum_mulShift (R := ZMod d) (R' := ℂ) m (ZMod.isPrimitive_stdAddChar d)
  simp only [om]
  rw [this]
  simp [ZMod.card]

lemma sum_om_erase (d : ℕ) [NeZero d] (m : ZMod d) :
    ∑ k ∈ univ.erase (0 : ZMod d), om d (k * m) = if m = 0 then (d : ℂ) - 1 else -1 := by
  have h := Finset.add_sum_erase univ (fun k : ZMod d => om d (k * m)) (mem_univ (0 : ZMod d))
  rw [sum_om] at h
  simp only [zero_mul, om_zero] at h
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte] at h ⊢; linear_combination h
  · simp only [hm, ↓reduceIte] at h ⊢; linear_combination h

lemma sum_om_erase_real (d : ℕ) [NeZero d] (m : ZMod d) :
    ∑ k ∈ univ.erase (0 : ZMod d), (om d (k * m)).re = if m = 0 then (d : ℝ) - 1 else -1 := by
  have := congrArg Complex.re (sum_om_erase d m)
  rw [Complex.re_sum] at this
  rw [this]
  split_ifs <;> simp

abbrev Vtx (d : ℕ) [NeZero d] := ZMod d × ZMod d × ZMod d

lemma psd_of_gram (d : ℕ) [NeZero d] {ι : Type*} (s : Finset ι) (F : ι → Vtx d → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (P : Vtx d → Vtx d → ℝ)
    (hP : ∀ u v, ((P u v : ℝ) : ℂ) = c * ∑ i ∈ s, F i u * star (F i v)) (z : Vtx d → ℝ) :
    0 ≤ ∑ u, ∑ v, z u * P u v * z v := by
  have key : ((∑ u, ∑ v, z u * P u v * z v : ℝ) : ℂ) =
      (c : ℂ) * ∑ i ∈ s, (∑ u, (z u : ℂ) * F i u) * star (∑ v, (z v : ℂ) * F i v) := by
    push_cast
    simp_rw [hP]
    simp only [Finset.mul_sum, Finset.sum_mul]
    simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc ∑ u, ∑ v, ∑ i ∈ s, (z u : ℂ) * ((c : ℂ) * (F i u * (starRingEnd ℂ) (F i v))) * (z v : ℂ)
        = ∑ u, ∑ i ∈ s, ∑ v, (z u : ℂ) * ((c : ℂ) * (F i u * (starRingEnd ℂ) (F i v))) * (z v : ℂ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i ∈ s, ∑ u, ∑ v, (z u : ℂ) * ((c : ℂ) * (F i u * (starRingEnd ℂ) (F i v))) * (z v : ℂ) := by
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          symm
          calc ∑ u, (c : ℂ) * ((z u : ℂ) * F i u * ∑ v, (z v : ℂ) * (starRingEnd ℂ) (F i v))
              = ∑ u, ∑ v, (c : ℂ) * ((z u : ℂ) * F i u * ((z v : ℂ) * (starRingEnd ℂ) (F i v))) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                ring
  have hre : (∑ u, ∑ v, z u * P u v * z v : ℝ) =
      c * ∑ i ∈ s, ‖∑ u, (z u : ℂ) * F i u‖ ^ 2 := by
    have := congrArg Complex.re key
    rw [Complex.ofReal_re] at this
    rw [this, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre]
  exact mul_nonneg hc (Finset.sum_nonneg fun i _ => sq_nonneg _)

noncomputable def sqd (d : ℕ) : ℝ := Real.sqrt d

noncomputable def w0 (d : ℕ) : ℝ := ((d : ℝ) + sqd d) / (2 * (d : ℝ) ^ 2)
noncomputable def w1 (d : ℕ) : ℝ := ((d : ℝ) - sqd d) / (2 * (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2)
noncomputable def w2 (d : ℕ) : ℝ := 1 / (d : ℝ) ^ 2

noncomputable def P0 (d : ℕ) [NeZero d] (_ _ : Vtx d) : ℝ := 1 / (d : ℝ) ^ 3

noncomputable def kap (d : ℕ) (m : ZMod d) : ℝ := if m = 0 then (d : ℝ) - 1 else -1

noncomputable def P1 (d : ℕ) [NeZero d] (u v : Vtx d) : ℝ :=
  (1 / (d : ℝ) ^ 3) * kap d (u.1 - v.1) * kap d (u.2.1 - v.2.1)

noncomputable def psi (d : ℕ) [NeZero d] (k s : ZMod d) (u : Vtx d) : ℂ :=
  om d (k * (u.2.2 + u.1 * s)) * (((1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) : ℝ) : ℂ)

noncomputable def P2 (d : ℕ) [NeZero d] (u v : Vtx d) : ℝ :=
  (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) *
    (∑ k ∈ univ.erase (0 : ZMod d), ∑ s : ZMod d, psi d k s u * star (psi d k s v)).re

noncomputable def Xm (d : ℕ) [NeZero d] (u v : Vtx d) : ℝ := w0 d * P0 d u v + w1 d * P1 d u v + w2 d * P2 d u v

lemma kap_eq (d : ℕ) (m : ZMod d) : kap d m = if m = 0 then (d : ℝ) - 1 else -1 := rfl
lemma kap_sub_eq (d : ℕ) (a b : ZMod d) : kap d (a - b) = if a = b then (d : ℝ) - 1 else -1 := by
  simp [kap, sub_eq_zero]

lemma P2_closed (d : ℕ) [NeZero d] (u v : Vtx d) : P2 d u v =
    (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) *
    ∑ s : ZMod d, (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) *
      (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) * kap d (u.2.2 - v.2.2 + (u.1 - v.1) * s) := by
  unfold P2
  congr 1
  rw [Finset.sum_comm]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_sum]
  have : ∀ k, (psi d k s u * star (psi d k s v)).re =
      (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) *
        (om d (k * (u.2.2 - v.2.2 + (u.1 - v.1) * s))).re := by
    intro k
    unfold psi
    rw [star_mul', star_om]
    simp only [Complex.star_def, Complex.conj_ofReal]
    have hom : om d (k * (u.2.2 + u.1 * s)) * om d (-(k * (v.2.2 + v.1 * s))) =
        om d (k * (u.2.2 - v.2.2 + (u.1 - v.1) * s)) := by
      rw [← om_add]; congr 1; ring
    rw [← hom]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [this]
  rw [← Finset.mul_sum, sum_om_erase_real]
  rfl

lemma sq_sq (d : ℕ) : sqd d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
lemma sq_pos (d : ℕ) (hd : 2 ≤ d) : 0 < sqd d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))

lemma sum_delta (d : ℕ) [NeZero d] (y : ZMod d) (g : ZMod d → ℝ) : ∑ s : ZMod d, (if y = s then (1:ℝ) else 0) * g s = g y := by
  simp

lemma sum_beta_beta (d : ℕ) [NeZero d] (y y' : ZMod d) :
    ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) * (1 / sqd d + if y' = s then (1 : ℝ) else 0)
      = 1 + 2 / sqd d + (if y = y' then 1 else 0) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcard : ∑ _s : ZMod d, (1 : ℝ) = d := by simp [ZMod.card]
  have e : ∀ s, (1 / sqd d + if y = s then (1 : ℝ) else 0) * (1 / sqd d + if y' = s then (1 : ℝ) else 0)
      = 1 / sqd d ^ 2 + (1 / sqd d) * (if y = s then (1:ℝ) else 0) + (1 / sqd d) * (if y' = s then (1:ℝ) else 0)
        + (if y = s then (1:ℝ) else 0) * (if y' = s then (1:ℝ) else 0) := fun s => by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ s : ZMod d, (if y = s then (1:ℝ) else 0) = 1 := by simp
  have h2 : ∑ s : ZMod d, (if y' = s then (1:ℝ) else 0) = 1 := by simp
  have h3 : ∑ s : ZMod d, (if y = s then (1:ℝ) else 0) * (if y' = s then (1:ℝ) else 0)
      = if y = y' then 1 else 0 := by
    have : ∀ s, (if y = s then (1:ℝ) else 0) * (if y' = s then (1:ℝ) else 0)
        = (if y = s then (1:ℝ) else 0) * (if y' = y then (1:ℝ) else 0) := by
      intro s; by_cases h : y = s
      · subst h; rfl
      · simp [h]
    simp_rw [this]
    rw [← Finset.sum_mul, h1, one_mul]
    by_cases h : y = y' <;> simp [h, eq_comm]
  rw [h1, h2, h3, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hsq : sqd d ^ 2 = d := sq_sq d
  have hs : sqd d ≠ 0 := by
    intro h; rw [h] at hsq; simp at hsq; exact hd0 hsq.symm
  field_simp
  split_ifs <;> nlinarith [hsq]


lemma kap_ne_zero_eq (d : ℕ) {m : ZMod d} (h : m ≠ 0) : kap d m = -1 := by simp [kap, h]
lemma kap_zero_eq (d : ℕ) : kap d 0 = (d : ℝ) - 1 := by simp [kap]

lemma sum_beta_beta_kap_const (d : ℕ) [NeZero d] (y y' : ZMod d) (g : ZMod d → ZMod d) (hg : ∀ s, g s ≠ 0) :
    ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) * (1 / sqd d + if y' = s then (1 : ℝ) else 0) * kap d (g s)
      = -(1 + 2 / sqd d + (if y = y' then 1 else 0)) := by
  simp_rw [fun s => kap_ne_zero_eq d (hg s)]
  rw [← Finset.sum_mul, sum_beta_beta]
  ring

lemma sum_beta_sq_kap_unique (d : ℕ) [NeZero d] (y s0 : ZMod d) (g : ZMod d → ZMod d) (hg : ∀ s, g s = 0 ↔ s = s0)
    (hs0 : s0 ≠ y) :
    ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 * kap d (g s)
      = -(1 + 2 / sqd d) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsq : sqd d ^ 2 = d := sq_sq d
  have hsplit := Finset.add_sum_erase univ
    (fun s : ZMod d => (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 * kap d (g s)) (mem_univ s0)
  have hrest : ∑ s ∈ univ.erase s0, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 * kap d (g s)
      = ∑ s ∈ univ.erase s0, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 * (-1) := by
    refine Finset.sum_congr rfl fun s hsm => ?_
    have : s ≠ s0 := (Finset.mem_erase.mp hsm).1
    rw [kap_ne_zero_eq d (fun h => this ((hg s).mp h))]
  have htot : ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 = 2 + 2 / sqd d := by
    have := sum_beta_beta d y y
    have hc : ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2 = ∑ s : ZMod d, (1 / sqd d + if y = s then (1 : ℝ) else 0) * (1 / sqd d + if y = s then (1 : ℝ) else 0) := Finset.sum_congr rfl fun s _ => by ring
    rw [hc, this]; simp only [↓reduceIte]; ring
  have herase : ∑ s ∈ univ.erase s0, (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2
      = (2 + 2 / sqd d) - (1 / sqd d) ^ 2 := by
    have h := Finset.add_sum_erase univ
      (fun s : ZMod d => (1 / sqd d + if y = s then (1 : ℝ) else 0) ^ 2) (mem_univ s0)
    rw [htot] at h
    have hy : ¬ y = s0 := fun h => hs0 h.symm
    simp only [hy, ↓reduceIte, add_zero] at h
    linarith
  rw [hrest] at hsplit
  simp_rw [mul_neg_one] at hsplit
  rw [Finset.sum_neg_distrib, herase] at hsplit
  have h0 : (1 / sqd d + if y = s0 then (1 : ℝ) else 0) ^ 2 * kap d (g s0) = (1 / sqd d) ^ 2 * ((d : ℝ) - 1) := by
    rw [(hg s0).mpr rfl, kap_zero_eq]
    have : ¬ y = s0 := fun h => hs0 h.symm
    simp [this]
  rw [h0] at hsplit
  have hsd : (1 / sqd d) ^ 2 * (d : ℝ) = 1 := by
    rw [div_pow, one_pow, ← hsq]; field_simp; exact mul_inv_cancel₀ (fun h => hd0 (by rw [← hsq, h]; ring))
  have hs2 : sqd d ≠ 0 := by
    intro h; rw [h] at hsq; simp at hsq; exact hd0 hsq.symm
  rw [← hsplit]
  have e1 : (1 / sqd d) ^ 2 * (d:ℝ) = 1 := hsd
  field_simp
  nlinarith [e1, hsq]

lemma P2_diag (d : ℕ) [NeZero d] (u : Vtx d) (hd : 2 ≤ d) : P2 d u u = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  rw [P2_closed]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsq : sqd d ^ 2 = d := sq_sq d
  have hsp : 0 < sqd d := sq_pos d hd
  have hsum : ∑ s : ZMod d, (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) *
      (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * kap d (u.2.2 - u.2.2 + (u.1 - u.1) * s)
      = ((d : ℝ) - 1) * (2 + 2 / sqd d) := by
    have e : ∀ s, kap d (u.2.2 - u.2.2 + (u.1 - u.1) * s) = (d : ℝ) - 1 := by
      intro s; simp [kap]
    simp_rw [e]
    rw [← Finset.sum_mul]
    have hc : ∑ s : ZMod d, (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) *
        (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) = 2 + 2 / sqd d := by
      rw [sum_beta_beta]; simp; ring
    rw [hc]; ring
  rw [hsum]
  field_simp
  nlinarith [hsq]

lemma P1_diag (d : ℕ) [NeZero d] (u : Vtx d) : P1 d u u = (1 / (d : ℝ) ^ 3) * ((d : ℝ) - 1) * ((d : ℝ) - 1) := by
  simp [P1, kap]

lemma kap_complex (d : ℕ) [NeZero d] (m : ZMod d) : ((kap d m : ℝ) : ℂ) = ∑ k ∈ univ.erase (0 : ZMod d), om d (k * m) := by
  rw [sum_om_erase]; unfold kap; split_ifs <;> push_cast <;> rfl

lemma P0_gram (d : ℕ) [NeZero d] (u v : Vtx d) : ((P0 d u v : ℝ) : ℂ) = (1 / (d : ℝ) ^ 3) * ∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) * star (1 : ℂ) := by
  simp [P0]

lemma P1_gram (d : ℕ) [NeZero d] (u v : Vtx d) : ((P1 d u v : ℝ) : ℂ) = (1 / (d : ℝ) ^ 3) *
    ∑ i ∈ (univ.erase (0 : ZMod d)) ×ˢ (univ.erase (0 : ZMod d)),
      om d (i.1 * u.1 + i.2 * u.2.1) * star (om d (i.1 * v.1 + i.2 * v.2.1)) := by
  unfold P1
  push_cast
  rw [mul_assoc, kap_complex, kap_complex, Finset.sum_mul_sum, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [star_om, ← om_add, ← om_add]
  congr 1
  ring

lemma psi_mul_star (d : ℕ) [NeZero d] (k s : ZMod d) (u v : Vtx d) : psi d k s u * star (psi d k s v) =
    ((((1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0)) : ℝ) : ℂ) *
      om d (k * (u.2.2 - v.2.2 + (u.1 - v.1) * s)) := by
  unfold psi
  rw [star_mul', star_om]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hom : om d (k * (u.2.2 + u.1 * s)) * om d (-(k * (v.2.2 + v.1 * s))) =
      om d (k * (u.2.2 - v.2.2 + (u.1 - v.1) * s)) := by
    rw [← om_add]; congr 1; ring
  rw [← hom]
  push_cast
  ring

lemma sum_psi_real (d : ℕ) [NeZero d] (u v : Vtx d) : (∑ k ∈ univ.erase (0 : ZMod d), ∑ s : ZMod d, psi d k s u * star (psi d k s v)) =
    ((∑ s : ZMod d, (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) *
      (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) * kap d (u.2.2 - v.2.2 + (u.1 - v.1) * s) : ℝ) : ℂ) := by
  simp_rw [psi_mul_star]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, ← kap_complex]

lemma P2_gram (d : ℕ) [NeZero d] (u v : Vtx d) : ((P2 d u v : ℝ) : ℂ) = (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) *
    ∑ i ∈ (univ.erase (0 : ZMod d)) ×ˢ (univ : Finset (ZMod d)), psi d i.1 i.2 u * star (psi d i.1 i.2 v) := by
  unfold P2
  rw [Finset.sum_product, sum_psi_real, Complex.ofReal_re]
  push_cast
  ring

lemma P2_symm (d : ℕ) [NeZero d] (u v : Vtx d) : P2 d u v = P2 d v u := by
  unfold P2
  congr 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  have h := congrArg Complex.re (show psi d k s u * star (psi d k s v) =
      star (psi d k s v * star (psi d k s u)) by rw [star_mul', star_star]; ring)
  rw [h, Complex.star_def, Complex.conj_re]

lemma P1_symm (d : ℕ) [NeZero d] (u v : Vtx d) : P1 d u v = P1 d v u := by
  unfold P1
  have h1 : kap d (u.1 - v.1) = kap d (v.1 - u.1) := by
    rw [kap_sub_eq, kap_sub_eq]; by_cases h : u.1 = v.1 <;> simp [h, eq_comm]
  have h2 : kap d (u.2.1 - v.2.1) = kap d (v.2.1 - u.2.1) := by
    rw [kap_sub_eq, kap_sub_eq]; by_cases h : u.2.1 = v.2.1 <;> simp [h, eq_comm]
  rw [h1, h2]

lemma Xm_symm (d : ℕ) [NeZero d] (u v : Vtx d) : Xm d u v = Xm d v u := by
  unfold Xm P0
  rw [P1_symm, P2_symm]

lemma two_le (d : ℕ) [Fact (Nat.Prime d)] : 2 ≤ d := (Fact.out : Nat.Prime d).two_le

lemma sum_kap (d : ℕ) [Fact (Nat.Prime d)] (a : ZMod d) : ∑ b : ZMod d, kap d (a - b) = 0 := by
  have h := Equiv.sum_comp (Equiv.subLeft a) (kap d)
  simp only [Equiv.subLeft_apply] at h
  rw [h]
  have h2 := Finset.add_sum_erase univ (kap d) (mem_univ (0 : ZMod d))
  rw [kap_zero_eq] at h2
  have h3 : ∑ b ∈ univ.erase (0 : ZMod d), kap d b = ∑ _b ∈ univ.erase (0 : ZMod d), (-1 : ℝ) :=
    Finset.sum_congr rfl fun b hb => kap_ne_zero_eq d (Finset.mem_erase.mp hb).1
  rw [h3, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at h2
  rw [nsmul_eq_mul] at h2
  have : 1 ≤ d := Nat.one_le_of_lt (Fact.out : Nat.Prime d).one_lt
  rw [Nat.cast_sub this] at h2
  push_cast at h2
  linarith

lemma P2_edge_A (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) (hx : u.1 = v.1) (ha : u.2.2 ≠ v.2.2) :
    P2 d u v = (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) * (-(1 + 2 / sqd d + if u.2.1 = v.2.1 then 1 else 0)) := by
  rw [P2_closed]
  congr 1
  apply sum_beta_beta_kap_const
  intro s
  rw [hx]
  simpa using sub_ne_zero.mpr ha

lemma P1_edge (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) : P1 d u v = (1 / (d : ℝ) ^ 3) *
    (if u.1 = v.1 then (d : ℝ) - 1 else -1) * (if u.2.1 = v.2.1 then (d : ℝ) - 1 else -1) := by
  unfold P1; rw [kap_sub_eq, kap_sub_eq]

lemma alg_A1 (d : ℕ) [Fact (Nat.Prime d)] (hd0 : (d:ℝ) ≠ 0) (hd1 : (d:ℝ) - 1 ≠ 0) :
    w0 d * (1 / (d : ℝ) ^ 3) + w1 d * ((1 / (d : ℝ) ^ 3) * ((d : ℝ) - 1) * ((d : ℝ) - 1))
      + w2 d * (-(1 / (d : ℝ) ^ 2)) = 0 := by
  unfold w0 w1 w2
  field_simp
  ring

lemma alg_A2 (d : ℕ) [Fact (Nat.Prime d)] (hd0 : (d:ℝ) ≠ 0) (hd1 : (d:ℝ) - 1 ≠ 0) (hs : sqd d ≠ 0) (hds : (d : ℝ) + sqd d ≠ 0) :
    w0 d * (1 / (d : ℝ) ^ 3) + w1 d * ((1 / (d : ℝ) ^ 3) * ((d : ℝ) - 1) * (-1))
      + w2 d * ((1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) * (-(1 + 2 / sqd d))) = 0 := by
  have hsq : sqd d ^ 2 = d := sq_sq d
  unfold w0 w1 w2
  field_simp
  ring_nf; rw [show sqd d ^ 2 = (d:ℝ) from hsq]; ring_nf; rw [show sqd d ^ 3 = d * sqd d by rw [pow_succ, hsq]]; ring

lemma Xm_edge_A1 (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) (hx : u.1 = v.1) (ha : u.2.2 ≠ v.2.2) (hy : u.2.1 = v.2.1) :
    Xm d u v = 0 := by
  have hd2 := two_le d
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hd1 : (d:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hP2 : P2 d u v = -(1 / (d : ℝ) ^ 2) := by
    rw [P2_edge_A d u v hx ha, hy]
    simp only [↓reduceIte]
    have hsq : sqd d ^ 2 = d := sq_sq d
    have hsp : 0 < sqd d := sq_pos d hd2
    field_simp
    nlinarith [hsq]
  unfold Xm
  rw [hP2, P1_edge, hx, hy]
  simp only [↓reduceIte, P0]
  exact alg_A1 d hd0 hd1

lemma Xm_edge_A2 (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) (hx : u.1 = v.1) (ha : u.2.2 ≠ v.2.2) (hy : u.2.1 ≠ v.2.1) :
    Xm d u v = 0 := by
  have hd2 := two_le d
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hd1 : (d:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hsp : 0 < sqd d := sq_pos d hd2
  have hP2 : P2 d u v = (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) * (-(1 + 2 / sqd d)) := by
    rw [P2_edge_A d u v hx ha]
    simp [hy]
  unfold Xm
  rw [hP2, P1_edge, hx]
  simp only [↓reduceIte, hy, P0]
  exact alg_A2 d hd0 hd1 hsp.ne' (by positivity)

lemma Xm_edge_B (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) (hy : u.2.1 = v.2.1) (hx : u.1 ≠ v.1)
    (hb : -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2) : Xm d u v = 0 := by
  have hd2 := two_le d
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hd1 : (d:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hsp : 0 < sqd d := sq_pos d hd2
  have hdx : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr hx
  set s0 : ZMod d := -(u.2.2 - v.2.2) * (u.1 - v.1)⁻¹ with hs0def
  have hg : ∀ s, u.2.2 - v.2.2 + (u.1 - v.1) * s = 0 ↔ s = s0 := by
    intro s
    constructor
    · intro h
      have : (u.1 - v.1) * s = -(u.2.2 - v.2.2) := by linear_combination h
      rw [hs0def]
      calc s = (u.1 - v.1)⁻¹ * ((u.1 - v.1) * s) := by field_simp
        _ = (u.1 - v.1)⁻¹ * -(u.2.2 - v.2.2) := by rw [this]
        _ = _ := by ring
    · intro h
      rw [h, hs0def]
      field_simp
      ring
  have hs0 : s0 ≠ u.2.1 := by
    intro h
    have h0 := (hg s0).mpr rfl
    rw [h] at h0
    apply hb
    rw [hy] at h0
    rw [hy]; linear_combination -h0
  have hP2 : P2 d u v = (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) * (-(1 + 2 / sqd d)) := by
    rw [P2_closed]
    congr 1
    have := sum_beta_sq_kap_unique d u.2.1 s0 (fun s => u.2.2 - v.2.2 + (u.1 - v.1) * s) hg hs0
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hy]
    ring
  unfold Xm
  rw [hP2, P1_edge, hy]
  simp only [↓reduceIte, hx, P0]
  linear_combination alg_A2 d hd0 hd1 hsp.ne' (by positivity)

lemma Xm_diag (d : ℕ) [Fact (Nat.Prime d)] (u : Vtx d) : Xm d u u = 1 / (d : ℝ) ^ 3 := by
  have hd2 := two_le d
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hd1 : (d:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  unfold Xm
  rw [P2_diag d u hd2, P1_diag]
  unfold w0 w1 w2 P0
  field_simp [show (d:ℝ) ≠ 0 by positivity]
  ring

lemma sum_diag (d : ℕ) [Fact (Nat.Prime d)] : ∑ u : Vtx d, Xm d u u = 1 := by
  simp_rw [Xm_diag]
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  push_cast
  field_simp

lemma sum_kap_all (d : ℕ) [Fact (Nat.Prime d)] : ∑ a : ZMod d, ∑ b : ZMod d, kap d (a - b) = 0 := by
  simp_rw [sum_kap]
  simp

lemma total_P1 (d : ℕ) [Fact (Nat.Prime d)] : ∑ u : Vtx d, ∑ v : Vtx d, P1 d u v = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x' _ => ?_
  unfold P1
  have h : ∑ y' : ZMod d, ∑ a' : ZMod d, (1 / (d : ℝ) ^ 3) * kap d (u.1 - x') * kap d (u.2.1 - y')
      = ((d : ℝ) * ((1 / (d : ℝ) ^ 3) * kap d (u.1 - x'))) * ∑ y' : ZMod d, kap d (u.2.1 - y') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [h, sum_kap, mul_zero]

lemma sum_om_all (d : ℕ) [Fact (Nat.Prime d)] {k : ZMod d} (hk : k ≠ 0) : ∑ a : ZMod d, om d (k * a) = 0 := by
  have := sum_om d k
  simp only [hk, ↓reduceIte] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

lemma total_P2 (d : ℕ) [Fact (Nat.Prime d)] : ∑ u : Vtx d, ∑ v : Vtx d, P2 d u v = 0 := by
  simp_rw [P2_closed]
  simp_rw [← Finset.mul_sum]
  suffices h : ∑ u : Vtx d, ∑ v : Vtx d, ∑ s : ZMod d,
      (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) *
        kap d (u.2.2 - v.2.2 + (u.1 - v.1) * s) = 0 by
    rw [h, mul_zero]
  have hswap : ∑ u : Vtx d, ∑ v : Vtx d, ∑ s : ZMod d,
      (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) *
        kap d (u.2.2 - v.2.2 + (u.1 - v.1) * s)
      = ∑ s : ZMod d, ∑ u : Vtx d, ∑ v : Vtx d,
      (1 / sqd d + if u.2.1 = s then (1 : ℝ) else 0) * (1 / sqd d + if v.2.1 = s then (1 : ℝ) else 0) *
        kap d (u.2.2 - v.2.2 + (u.1 - v.1) * s) := by
    calc _ = ∑ u : Vtx d, ∑ s : ZMod d, ∑ v : Vtx d, _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ s : ZMod d, ∑ u : Vtx d, ∑ v : Vtx d, _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  have inner : ∀ a : ZMod d, ∀ x' : ZMod d, ∀ y' : ZMod d, ∑ a' : ZMod d,
      (1 / sqd d + if y = s then (1 : ℝ) else 0) * (1 / sqd d + if y' = s then (1 : ℝ) else 0) *
        kap d (a - a' + (x - x') * s) = 0 := by
    intro a x' y'
    rw [← Finset.mul_sum]
    have h := Equiv.sum_comp (Equiv.subLeft (a + (x - x') * s)) (kap d)
    simp only [Equiv.subLeft_apply] at h
    have h2 : ∑ a' : ZMod d, kap d (a - a' + (x - x') * s) = ∑ a' : ZMod d, kap d ((a + (x - x') * s) - a') :=
      Finset.sum_congr rfl fun a' _ => by congr 1; ring
    rw [h2, h]
    have := sum_kap d 0
    simp only [zero_sub] at this
    have h3 : ∑ b : ZMod d, kap d (-b) = ∑ b : ZMod d, kap d b := by
      have := Equiv.sum_comp (Equiv.neg (ZMod d)) (kap d)
      simpa using this
    rw [h3] at this
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
  exact inner a x' y'

lemma total_P0 (d : ℕ) [Fact (Nat.Prime d)] : ∑ u : Vtx d, ∑ v : Vtx d, P0 d u v = (d : ℝ) ^ 3 := by
  simp only [P0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  push_cast
  field_simp

lemma total_X (d : ℕ) [Fact (Nat.Prime d)] : ∑ u : Vtx d, ∑ v : Vtx d, Xm d u v = (d : ℝ) * ((d : ℝ) + sqd d) / 2 := by
  unfold Xm
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [total_P0, total_P1, total_P2]
  unfold w0
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp
  ring

lemma weights_nonneg (d : ℕ) [Fact (Nat.Prime d)] : 0 ≤ w0 d ∧ 0 ≤ w1 d ∧ 0 ≤ w2 d := by
  have hd2 := two_le d
  have hs : sqd d ≤ d := by
    have hsq : sqd d ^ 2 = d := sq_sq d
    have hsp : 0 ≤ sqd d := Real.sqrt_nonneg _
    have : (2:ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith
  have hsp : 0 ≤ sqd d := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold w0; positivity
  · unfold w1
    apply div_nonneg
    · linarith
    · positivity
  · unfold w2; positivity

lemma Xm_psd (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) : 0 ≤ ∑ u, ∑ v, z u * Xm d u v * z v := by
  have hd2 := two_le d
  obtain ⟨hw0, hw1, hw2⟩ := weights_nonneg d
  have h0 : 0 ≤ ∑ u, ∑ v, z u * P0 d u v * z v := by
    refine psd_of_gram d {()} (fun _ _ => 1) (1 / (d : ℝ) ^ 3) (by positivity) _ ?_ z
    intro u v; have := P0_gram d u v; push_cast; exact this
  have h1 : 0 ≤ ∑ u, ∑ v, z u * P1 d u v * z v := by
    refine psd_of_gram d ((univ.erase (0 : ZMod d)) ×ˢ (univ.erase (0 : ZMod d))) (fun i : ZMod d × ZMod d => fun u => om d (i.1 * u.1 + i.2 * u.2.1)) (1 / (d : ℝ) ^ 3) (by positivity) _ ?_ z
    intro u v; have := P1_gram d u v; push_cast; exact this
  have h2 : 0 ≤ ∑ u, ∑ v, z u * P2 d u v * z v := by
    have hsp : 0 < sqd d := sq_pos d hd2
    refine psd_of_gram d ((univ.erase (0 : ZMod d)) ×ˢ (univ : Finset (ZMod d))) (fun i : ZMod d × ZMod d => fun u => psi d i.1 i.2 u) (1 / (2 * (d : ℝ) * ((d : ℝ) + sqd d))) (by positivity) _ ?_ z
    intro u v; have := P2_gram d u v; push_cast; exact this
  have e : ∑ u, ∑ v, z u * Xm d u v * z v =
      w0 d * (∑ u, ∑ v, z u * P0 d u v * z v) + w1 d * (∑ u, ∑ v, z u * P1 d u v * z v)
      + w2 d * (∑ u, ∑ v, z u * P2 d u v * z v) := by
    unfold Xm
    simp_rw [Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg hw0 h0) (mul_nonneg hw1 h1)) (mul_nonneg hw2 h2)

noncomputable def c1 (d : ℕ) : ℝ := -((d : ℝ) * ((d : ℝ) - sqd d)) / (2 * ((d : ℝ) - 1))
noncomputable def c2 (d : ℕ) : ℝ := -((d : ℝ) ^ 2) / (2 * ((d : ℝ) - 1))
noncomputable def Tv (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + sqd d) / 2

noncomputable def Bm (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) : ℝ :=
  1 + (if u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2 then c1 d else 0)
    + (if u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2 then c2 d else 0)
    + (if u.2.1 = v.2.1 ∧ u.1 ≠ v.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2 then c2 d else 0)

lemma Bm_eq_one_or_adj (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) : Bm d u v = 1 ∨
    ((u.1 = v.1 ∧ u.2.2 ≠ v.2.2) ∨ (u.2.1 = v.2.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2)) := by
  unfold Bm
  by_cases h1 : u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2
  · right; left; exact ⟨h1.1, h1.2.2⟩
  · by_cases h2 : u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2
    · right; left; exact ⟨h2.1, h2.2.2⟩
    · by_cases h3 : u.2.1 = v.2.1 ∧ u.1 ≠ v.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2
      · right; right; exact ⟨h3.1, h3.2.2⟩
      · left; simp [h1, h2, h3]

lemma sum_B_X (d : ℕ) [Fact (Nat.Prime d)] (X : Vtx d → Vtx d → ℝ)
    (hzero : ∀ u v, ((u.1 = v.1 ∧ u.2.2 ≠ v.2.2) ∨
      (u.2.1 = v.2.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2)) → X u v = 0) :
    ∑ u, ∑ v, Bm d u v * X u v = ∑ u, ∑ v, X u v := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rcases Bm_eq_one_or_adj d u v with h | h
  · rw [h, one_mul]
  · rw [hzero u v h, mul_zero]

noncomputable def fk (d : ℕ) [NeZero d] (z : Vtx d → ℝ) (k x y : ZMod d) : ℂ := ∑ a : ZMod d, (z (x, y, a) : ℂ) * om d (k * a)

lemma parseval (d : ℕ) [NeZero d] (z : Vtx d → ℝ) (x y x' y' : ZMod d) :
    ∑ k : ZMod d, fk d z k x y * star (fk d z k x' y') = (d : ℂ) * ∑ a : ZMod d, (z (x, y, a) : ℂ) * (z (x', y', a) : ℂ) := by
  unfold fk
  simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, star_om]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : ZMod d, ∑ b : ZMod d, ∑ k : ZMod d,
      (z (x, y, a) : ℂ) * om d (k * a) * ((z (x', y', b) : ℂ) * om d (-(k * b)))
      = ∑ b : ZMod d, (z (x, y, a) : ℂ) * (z (x', y', b) : ℂ) * ∑ k : ZMod d, om d (k * (a - b)) := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hom : om d (k * a) * om d (-(k * b)) = om d (k * (a - b)) := by rw [← om_add]; congr 1; ring
    linear_combination ((z (x, y, a) : ℂ) * (z (x', y', b) : ℂ)) * hom
  have hswap : ∑ a, ∑ k, ∑ b, (z (x, y, a) : ℂ) * om d (k * a) * ((z (x', y', b) : ℂ) * om d (-(k * b)))
      = ∑ a, ∑ b, ∑ k, (z (x, y, a) : ℂ) * om d (k * a) * ((z (x', y', b) : ℂ) * om d (-(k * b))) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap]
  simp only [this]
  simp only [sum_om]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
    ring
  · intro b _ hb
    have : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    simp [this]
  · intro h; exact absurd (mem_univ a) h

lemma fk_zero (d : ℕ) [NeZero d] (z : Vtx d → ℝ) (x y : ZMod d) : fk d z 0 x y = ((∑ a : ZMod d, z (x, y, a) : ℝ) : ℂ) := by
  unfold fk; simp [om_zero]

lemma parseval_self (d : ℕ) [NeZero d] (z : Vtx d → ℝ) (x y : ZMod d) :
    ∑ k : ZMod d, ‖fk d z k x y‖ ^ 2 = (d : ℝ) * ∑ a : ZMod d, z (x, y, a) ^ 2 := by
  have h := parseval d z x y x y
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  have lhs : ∀ k, (fk d z k x y * star (fk d z k x y)).re = ‖fk d z k x y‖ ^ 2 := by
    intro k; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [lhs] at hre
  rw [hre]
  have hc : (↑d * ∑ a, (z (x, y, a) : ℂ) * (z (x, y, a) : ℂ)).re = (d : ℝ) * ∑ a, z (x, y, a) ^ 2 := by
    rw [show (↑d * ∑ a, (z (x, y, a) : ℂ) * (z (x, y, a) : ℂ)) = (((d : ℝ) * ∑ a, z (x, y, a) * z (x, y, a) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hc]

lemma sum_pairs_ne (d : ℕ) [NeZero d] (f : ZMod d → ZMod d → ℝ) :
    ∑ a : ZMod d, ∑ b : ZMod d, (if a ≠ b then f a b else 0) = ∑ a, ∑ b, f a b - ∑ a, f a a := by
  have h : ∀ a b, (if a ≠ b then f a b else 0) = f a b - (if a = b then f a b else 0) := by
    intro a b; by_cases hab : a = b <;> simp [hab]
  simp_rw [h, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

noncomputable def Mm (d : ℕ) [Fact (Nat.Prime d)] (u v : Vtx d) : ℝ := (if u = v then Tv d else 0) - Bm d u v


lemma quad_B (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) :
    ∑ u : Vtx d, ∑ v : Vtx d, z u * Bm d u v * z v =
      (∑ u : Vtx d, z u) ^ 2
      + c1 d * ∑ u : Vtx d, ∑ v : Vtx d, (if u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2 then z u * z v else 0)
      + c2 d * ∑ u : Vtx d, ∑ v : Vtx d, (if u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2 then z u * z v else 0)
      + c2 d * ∑ u : Vtx d, ∑ v : Vtx d,
          (if u.2.1 = v.2.1 ∧ u.1 ≠ v.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2 then z u * z v else 0) := by
  rw [pow_two, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold Bm
  split_ifs <;> ring

noncomputable def Sf (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) (x y : ZMod d) : ℝ := ∑ a : ZMod d, z (x, y, a)

lemma sum_ite_eq_left {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ b, (if a = b then f b else 0) = f a := by simp

lemma Q1_eq (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) :
    ∑ u : Vtx d, ∑ v : Vtx d, (if u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2 then z u * z v else 0)
    = ∑ x : ZMod d, ∑ y : ZMod d, (Sf d z x y ^ 2 - ∑ a : ZMod d, z (x, y, a) ^ 2) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hx : ∀ a : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d, ∑ a' : ZMod d,
      (if (x, y, a).1 = (x', y', a').1 ∧ (x, y, a).2.1 = (x', y', a').2.1 ∧ (x, y, a).2.2 ≠ (x', y', a').2.2
        then z (x, y, a) * z (x', y', a') else 0)
      = ∑ a' : ZMod d, (if a ≠ a' then z (x, y, a) * z (x, y, a') else 0) := by
    intro a
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun a' _ => ?_
        simp
      · intro y' _ hy
        refine Finset.sum_eq_zero fun a' _ => ?_
        simp [Ne.symm hy]
      · intro h; exact absurd (mem_univ y) h
    · intro x' _ hx
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun a' _ => ?_
      simp [Ne.symm hx]
    · intro h; exact absurd (mem_univ x) h
  simp only [hx]
  unfold Sf
  rw [pow_two, Finset.sum_mul_sum]
  rw [sum_pairs_ne]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

lemma parseval_gen (d : ℕ) [Fact (Nat.Prime d)] (g : ZMod d → ZMod d → ℝ) (y y' : ZMod d) :
    ∑ k : ZMod d, (∑ a : ZMod d, (g y a : ℂ) * om d (k * a)) *
        star (∑ a' : ZMod d, (g y' a' : ℂ) * om d (k * a')) =
      (d : ℂ) * ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ) := by
  let z : Vtx d → ℝ := fun u => g u.2.1 u.2.2
  have := parseval d z 0 y 0 y'
  simpa [fk, z] using this

lemma Q_block_fourier (d : ℕ) [Fact (Nat.Prime d)] (g : ZMod d → ZMod d → ℝ) :
    ∑ y : ZMod d, ∑ y' : ZMod d, (if y ≠ y' then
      ∑ a : ZMod d, ∑ a' : ZMod d, (if a ≠ a' then g y a * g y' a' else 0) else 0) =
    (((d : ℝ) - 1) / (d : ℝ)) * ((∑ y : ZMod d, ∑ a : ZMod d, g y a) ^ 2 -
        ∑ y : ZMod d, (∑ a : ZMod d, g y a) ^ 2) -
    (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d),
      (‖∑ y : ZMod d, ∑ a : ZMod d, (g y a : ℂ) * om d (k * a)‖ ^ 2 -
        ∑ y : ZMod d, ‖∑ a : ZMod d, (g y a : ℂ) * om d (k * a)‖ ^ 2) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let S : ZMod d → ℝ := fun y => ∑ a : ZMod d, g y a
  let F : ZMod d → ZMod d → ℂ := fun k y => ∑ a : ZMod d, (g y a : ℂ) * om d (k * a)
  have hinner : ∀ y y' : ZMod d,
      ∑ a : ZMod d, ∑ a' : ZMod d, (if a ≠ a' then g y a * g y' a' else 0) =
      S y * S y' - ∑ a : ZMod d, g y a * g y' a := by
    intro y y'
    rw [sum_pairs_ne]
    simp [S, Finset.sum_mul_sum]
  simp_rw [hinner]
  rw [sum_pairs_ne]
  have h1 : ∑ y : ZMod d, ∑ y' : ZMod d, (S y * S y' - ∑ a : ZMod d, g y a * g y' a) -
      ∑ y : ZMod d, (S y * S y - ∑ a : ZMod d, g y a * g y a) =
      ((∑ y : ZMod d, S y) ^ 2 - ∑ y : ZMod d, S y ^ 2) -
      (∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, g y a * g y' a -
        ∑ y : ZMod d, ∑ a : ZMod d, g y a * g y a) := by
    simp only [Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
    ring
  rw [h1]
  have h2 : ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, g y a * g y' a =
      (1 / (d : ℝ)) * ∑ k : ZMod d, ‖∑ y : ZMod d, F k y‖ ^ 2 := by
    have hc : ((d : ℝ) : ℂ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ) =
        ∑ k : ZMod d, (∑ y : ZMod d, F k y) * star (∑ y' : ZMod d, F k y') := by
      calc ((d : ℝ) : ℂ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ)
          = ∑ y : ZMod d, ∑ y' : ZMod d, (d : ℂ) * ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ) := by
            simp only [Finset.mul_sum]; push_cast; rfl
        _ = ∑ y : ZMod d, ∑ y' : ZMod d, ∑ k : ZMod d, F k y * star (F k y') := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
            exact (parseval_gen d g y y').symm
        _ = ∑ k : ZMod d, ∑ y : ZMod d, ∑ y' : ZMod d, F k y * star (F k y') := by
            calc _ = ∑ y : ZMod d, ∑ k : ZMod d, ∑ y' : ZMod d, F k y * star (F k y') :=
                  Finset.sum_congr rfl fun y _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_sum, Finset.sum_mul_sum]
    have hre := congrArg Complex.re hc
    have hlhs : (((d : ℝ) : ℂ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ)).re =
        (d : ℝ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, g y a * g y' a := by
      rw [show ((d : ℝ) : ℂ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, (g y a : ℂ) * (g y' a : ℂ) =
          (((d : ℝ) * ∑ y : ZMod d, ∑ y' : ZMod d, ∑ a : ZMod d, g y a * g y' a : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have hrhs : (∑ k : ZMod d, (∑ y : ZMod d, F k y) * star (∑ y' : ZMod d, F k y')).re =
        ∑ k : ZMod d, ‖∑ y : ZMod d, F k y‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    field_simp
    linarith
  have h3 : ∑ y : ZMod d, ∑ a : ZMod d, g y a * g y a =
      (1 / (d : ℝ)) * ∑ k : ZMod d, ∑ y : ZMod d, ‖F k y‖ ^ 2 := by
    have hc : ∀ y : ZMod d, (d : ℝ) * ∑ a : ZMod d, g y a * g y a = ∑ k : ZMod d, ‖F k y‖ ^ 2 := by
      intro y
      have hp := congrArg Complex.re (parseval_gen d g y y)
      rw [Complex.re_sum] at hp
      have hl : ∀ k : ZMod d, ((∑ a : ZMod d, (g y a : ℂ) * om d (k * a)) *
          star (∑ a' : ZMod d, (g y a' : ℂ) * om d (k * a'))).re = ‖F k y‖ ^ 2 := fun k => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hl] at hp
      rw [hp]
      rw [show (d : ℂ) * ∑ a : ZMod d, (g y a : ℂ) * (g y a : ℂ) =
          (((d : ℝ) * ∑ a : ZMod d, g y a * g y a : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hsum : (d : ℝ) * ∑ y : ZMod d, ∑ a : ZMod d, g y a * g y a =
        ∑ k : ZMod d, ∑ y : ZMod d, ‖F k y‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [hc]
      rw [Finset.sum_comm]
    have hdiv : (∑ y : ZMod d, ∑ a : ZMod d, g y a * g y a) =
        (1 / (d : ℝ)) * ((d : ℝ) * ∑ y : ZMod d, ∑ a : ZMod d, g y a * g y a) := by
      field_simp
    rw [hdiv, hsum]
  rw [h2, h3]
  have hsplit1 := Finset.add_sum_erase univ (fun k : ZMod d => ‖∑ y : ZMod d, F k y‖ ^ 2) (mem_univ (0 : ZMod d))
  have hsplit2 := Finset.add_sum_erase univ (fun k : ZMod d => ∑ y : ZMod d, ‖F k y‖ ^ 2) (mem_univ (0 : ZMod d))
  have hF0 : ∀ y : ZMod d, F 0 y = (S y : ℂ) := fun y => by simp [F, S, om_zero]
  have hn0 : ‖∑ y : ZMod d, F 0 y‖ ^ 2 = (∑ y : ZMod d, S y) ^ 2 := by
    simp_rw [hF0]
    rw [show (∑ y : ZMod d, (S y : ℂ)) = ((∑ y : ZMod d, S y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn1 : ∑ y : ZMod d, ‖F 0 y‖ ^ 2 = ∑ y : ZMod d, S y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hF0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hsplit1, ← hsplit2, hn0, hn1, Finset.sum_sub_distrib]
  field_simp
  ring

lemma Q2_eq (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) :
    ∑ u : Vtx d, ∑ v : Vtx d, (if u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2 then z u * z v else 0) =
    (((d : ℝ) - 1) / (d : ℝ)) * (∑ x : ZMod d, (∑ y : ZMod d, Sf d z x y) ^ 2 -
        ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y ^ 2) -
    (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d),
      (∑ x : ZMod d, ‖∑ y : ZMod d, fk d z k x y‖ ^ 2 -
        ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2) := by
  have h1 : ∑ u : Vtx d, ∑ v : Vtx d, (if u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2 then z u * z v else 0) =
      ∑ x : ZMod d, ∑ y : ZMod d, ∑ y' : ZMod d, (if y ≠ y' then
        ∑ a : ZMod d, ∑ a' : ZMod d, (if a ≠ a' then z (x, y, a) * z (x, y', a') else 0) else 0) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have hx : ∀ a : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d, ∑ a' : ZMod d,
        (if x = x' ∧ y ≠ y' ∧ a ≠ a' then z (x, y, a) * z (x', y', a') else 0) =
        ∑ y' : ZMod d, ∑ a' : ZMod d, (if y ≠ y' ∧ a ≠ a' then z (x, y, a) * z (x, y', a') else 0) := by
      intro a
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun a' _ => by simp [Ne.symm hx']
      · intro h; exact absurd (mem_univ x) h
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    by_cases hy : y ≠ y'
    · simp [hy]
    · simp [hy]
  rw [h1]
  have hblk : ∀ x : ZMod d,
      ∑ y : ZMod d, ∑ y' : ZMod d, (if y ≠ y' then
        ∑ a : ZMod d, ∑ a' : ZMod d, (if a ≠ a' then z (x, y, a) * z (x, y', a') else 0) else 0) =
      (((d : ℝ) - 1) / (d : ℝ)) * ((∑ y : ZMod d, Sf d z x y) ^ 2 - ∑ y : ZMod d, Sf d z x y ^ 2) -
      (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d),
        (‖∑ y : ZMod d, fk d z k x y‖ ^ 2 - ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2) :=
    fun x => Q_block_fourier d (fun y a => z (x, y, a))
  simp_rw [hblk]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_sub_distrib]

lemma Q3_eq (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) :
    ∑ u : Vtx d, ∑ v : Vtx d,
        (if u.2.1 = v.2.1 ∧ u.1 ≠ v.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2 then z u * z v else 0) =
    (((d : ℝ) - 1) / (d : ℝ)) * (∑ y : ZMod d, (∑ x : ZMod d, Sf d z x y) ^ 2 -
        ∑ y : ZMod d, ∑ x : ZMod d, Sf d z x y ^ 2) -
    (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d),
      (∑ y : ZMod d, ‖∑ x : ZMod d, om d (k * x * y) * fk d z k x y‖ ^ 2 -
        ∑ y : ZMod d, ∑ x : ZMod d, ‖fk d z k x y‖ ^ 2) := by
  have h1 : ∑ u : Vtx d, ∑ v : Vtx d,
        (if u.2.1 = v.2.1 ∧ u.1 ≠ v.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2 then z u * z v else 0) =
      ∑ y : ZMod d, ∑ x : ZMod d, ∑ x' : ZMod d, (if x ≠ x' then
        ∑ b : ZMod d, ∑ b' : ZMod d, (if b ≠ b' then z (x, y, b - x * y) * z (x', y, b' - x' * y) else 0) else 0) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    have hy : ∀ a : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d, ∑ a' : ZMod d,
        (if y = y' ∧ x ≠ x' ∧ -(x * y) - a ≠ -(x' * y') - a' then z (x, y, a) * z (x', y', a') else 0) =
        ∑ x' : ZMod d, ∑ a' : ZMod d, (if x ≠ x' ∧ a + x * y ≠ a' + x' * y then z (x, y, a) * z (x', y, a') else 0) := by
      intro a
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun a' _ => ?_
        have hiff : (-(x * y) - a ≠ -(x' * y) - a') ↔ (a + x * y ≠ a' + x' * y) := by
          constructor <;> intro h heq <;> apply h <;> linear_combination -heq
        simp [hiff]
      · intro y' _ hy'; exact Finset.sum_eq_zero fun a' _ => by simp [Ne.symm hy']
      · intro h; exact absurd (mem_univ y) h
    simp_rw [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx : x ≠ x'
    · simp [hx]
      have ea := Equiv.sum_comp (Equiv.subRight (x * y))
        (fun a : ZMod d => ∑ a' : ZMod d, (if a + x * y = a' + x' * y then 0 else z (x, y, a) * z (x', y, a')))
      rw [← ea]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.subRight_apply]
      have eb := Equiv.sum_comp (Equiv.subRight (x' * y))
        (fun a' : ZMod d => (if b - x * y + x * y = a' + x' * y then 0 else z (x, y, b - x * y) * z (x', y, a')))
      rw [← eb]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    · simp [hx]
  rw [h1]
  have hS : ∀ y x : ZMod d, ∑ b : ZMod d, z (x, y, b - x * y) = Sf d z x y := by
    intro y x
    have := Equiv.sum_comp (Equiv.subRight (x * y)) (fun a : ZMod d => z (x, y, a))
    simpa [Sf] using this
  have hF : ∀ k y x : ZMod d, ∑ b : ZMod d, (z (x, y, b - x * y) : ℂ) * om d (k * b) =
      om d (k * x * y) * fk d z k x y := by
    intro k y x
    have := Equiv.sum_comp (Equiv.addRight (x * y)) (fun b : ZMod d => (z (x, y, b - x * y) : ℂ) * om d (k * b))
    rw [← this]
    unfold fk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hom : om d (k * (a + x * y)) = om d (k * x * y) * om d (k * a) := by
      rw [← om_add]; congr 1; ring
    rw [hom]; ring
  have hnorm : ∀ k y x : ZMod d, ‖om d (k * x * y) * fk d z k x y‖ = ‖fk d z k x y‖ := by
    intro k y x; rw [norm_mul, om_norm, one_mul]
  have hblk : ∀ y : ZMod d,
      ∑ x : ZMod d, ∑ x' : ZMod d, (if x ≠ x' then
        ∑ b : ZMod d, ∑ b' : ZMod d, (if b ≠ b' then z (x, y, b - x * y) * z (x', y, b' - x' * y) else 0) else 0) =
      (((d : ℝ) - 1) / (d : ℝ)) * ((∑ x : ZMod d, Sf d z x y) ^ 2 - ∑ x : ZMod d, Sf d z x y ^ 2) -
      (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d),
        (‖∑ x : ZMod d, om d (k * x * y) * fk d z k x y‖ ^ 2 - ∑ x : ZMod d, ‖fk d z k x y‖ ^ 2) := by
    intro y
    rw [Q_block_fourier d (fun x b => z (x, y, b - x * y))]
    simp_rw [hS, hF, hnorm]
  simp_rw [hblk]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_sub_distrib]

lemma complex_norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma complex_norm_sq_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  have h : (a + b) * star (a + b) = a * star a + b * star b + a * star b + star (a * star b) := by
    rw [star_add, star_mul', star_star]; ring
  rw [h, Complex.add_re, Complex.add_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

lemma complex_norm_sq_sub (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
  have := complex_norm_sq_add a (-b)
  rw [sub_eq_add_neg, this, norm_neg, star_neg, mul_neg, Complex.neg_re]
  ring

lemma dft_parseval (d : ℕ) [Fact (Nat.Prime d)] (k : ZMod d) (hk : k ≠ 0) (r : ZMod d → ℂ) :
    ∑ y : ZMod d, ‖∑ x : ZMod d, r x * om d (k * x * y)‖ ^ 2 = (d : ℝ) * ∑ x : ZMod d, ‖r x‖ ^ 2 := by
  have hc : ∑ y : ZMod d, (∑ x : ZMod d, r x * om d (k * x * y)) *
      star (∑ x' : ZMod d, r x' * om d (k * x' * y)) =
      (d : ℂ) * ∑ x : ZMod d, r x * star (r x) := by
    have hexp : ∀ y : ZMod d, (∑ x : ZMod d, r x * om d (k * x * y)) *
        star (∑ x' : ZMod d, r x' * om d (k * x' * y)) =
        ∑ x : ZMod d, ∑ x' : ZMod d, r x * star (r x') * om d (y * (k * (x - x'))) := by
      intro y
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [star_mul', star_om]
      have hom : om d (k * x * y) * om d (-(k * x' * y)) = om d (y * (k * (x - x'))) := by
        rw [← om_add]; congr 1; ring
      linear_combination (r x * star (r x')) * hom
    simp_rw [hexp]
    calc ∑ y : ZMod d, ∑ x : ZMod d, ∑ x' : ZMod d, r x * star (r x') * om d (y * (k * (x - x')))
        = ∑ x : ZMod d, ∑ y : ZMod d, ∑ x' : ZMod d, r x * star (r x') * om d (y * (k * (x - x'))) :=
          Finset.sum_comm
      _ = ∑ x : ZMod d, ∑ x' : ZMod d, ∑ y : ZMod d, r x * star (r x') * om d (y * (k * (x - x'))) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod d, ∑ x' : ZMod d, r x * star (r x') * (if k * (x - x') = 0 then (d : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [← Finset.mul_sum, sum_om]
      _ = (d : ℂ) * ∑ x : ZMod d, r x * star (r x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp; ring
          · intro x' _ hx'
            have hne : k * (x - x') ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr (Ne.symm hx'))
            simp [hne]
          · intro h; exact absurd (mem_univ x) h
  have hre := congrArg Complex.re hc
  rw [Complex.re_sum] at hre
  simp_rw [← complex_norm_sq_eq] at hre
  rw [hre]
  rw [show (d : ℂ) * ∑ x : ZMod d, r x * star (r x) =
      (((d : ℝ) * ∑ x : ZMod d, ‖r x‖ ^ 2 : ℝ) : ℂ) by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl]
  rw [Complex.ofReal_re]

lemma k_ne_zero_bound (d : ℕ) [Fact (Nat.Prime d)] (k : ZMod d) (hk : k ≠ 0) (f : ZMod d → ZMod d → ℂ) :
    ∑ x : ZMod d, ‖∑ y : ZMod d, f x y‖ ^ 2 + ∑ y : ZMod d, ‖∑ x : ZMod d, om d (k * x * y) * f x y‖ ^ 2 ≤
      ((d : ℝ) + sqd d) * ∑ x : ZMod d, ∑ y : ZMod d, ‖f x y‖ ^ 2 := by
  have hd2 := two_le d
  have hsp : 0 < sqd d := sq_pos d hd2
  have hsq : sqd d ^ 2 = d := sq_sq d
  let r : ZMod d → ℂ := fun x => ∑ y : ZMod d, f x y
  let c : ZMod d → ℂ := fun y => ∑ x : ZMod d, om d (k * x * y) * f x y
  let h : ZMod d → ZMod d → ℂ := fun x y => r x + om d (-(k * x * y)) * c y
  let Rhat : ZMod d → ℂ := fun y => ∑ x : ZMod d, r x * om d (k * x * y)
  let N : ℝ := ∑ x : ZMod d, ‖r x‖ ^ 2 + ∑ y : ZMod d, ‖c y‖ ^ 2
  have h_inner : ∑ x : ZMod d, ∑ y : ZMod d, (f x y * star (h x y)).re = N := by
    have h1 : ∑ x : ZMod d, ∑ y : ZMod d, f x y * star (h x y) =
        (∑ x : ZMod d, r x * star (r x)) + (∑ y : ZMod d, c y * star (c y)) := by
      have hexp : ∀ x y, f x y * star (h x y) =
          f x y * star (r x) + (om d (k * x * y) * f x y) * star (c y) := by
        intro x y
        simp only [h, star_add, star_mul', star_om, neg_neg]
        ring
      simp_rw [hexp, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.add_re] at hre
    simp_rw [← complex_norm_sq_eq] at hre
    exact hre
  have h_cross : 2 * ∑ y : ZMod d, (Rhat y * star (c y)).re ≤ sqd d * N := by
    have hnn : ∀ y : ZMod d, 0 ≤ ‖Rhat y - ((sqd d : ℝ) : ℂ) * c y‖ ^ 2 := fun y => sq_nonneg _
    have hexp : ∀ y : ZMod d, 2 * sqd d * (Rhat y * star (c y)).re ≤ ‖Rhat y‖ ^ 2 + (d : ℝ) * ‖c y‖ ^ 2 := by
      intro y
      have h0 := hnn y
      rw [complex_norm_sq_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le,
        mul_pow, hsq, star_mul', Complex.star_def, Complex.conj_ofReal] at h0
      have hre : (Rhat y * ((sqd d : ℂ) * starRingEnd ℂ (c y))).re = sqd d * (Rhat y * star (c y)).re := by
        rw [show Rhat y * ((sqd d : ℂ) * starRingEnd ℂ (c y)) = (sqd d : ℂ) * (Rhat y * star (c y)) by
          rw [Complex.star_def]; ring, Complex.re_ofReal_mul]
      rw [hre] at h0
      linarith
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hexp y
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, dft_parseval d k hk r] at hsum
    have hmul : 2 * sqd d * ∑ y : ZMod d, (Rhat y * star (c y)).re ≤ sqd d * (sqd d * N) := by
      calc 2 * sqd d * ∑ y : ZMod d, (Rhat y * star (c y)).re
          ≤ (d : ℝ) * ∑ x : ZMod d, ‖r x‖ ^ 2 + (d : ℝ) * ∑ y : ZMod d, ‖c y‖ ^ 2 := hsum
        _ = sqd d * (sqd d * N) := by
          simp only [N]; rw [← mul_assoc, ← pow_two, hsq]; ring
    nlinarith
  have h_norm : ∑ x : ZMod d, ∑ y : ZMod d, ‖h x y‖ ^ 2 ≤ ((d : ℝ) + sqd d) * N := by
    have hexp : ∀ x y : ZMod d, ‖h x y‖ ^ 2 = ‖r x‖ ^ 2 + ‖c y‖ ^ 2 + 2 * (r x * om d (k * x * y) * star (c y)).re := by
      intro x y
      simp only [h]
      rw [complex_norm_sq_add, norm_mul, om_norm, one_mul, star_mul', star_om, neg_neg]
      congr 2; congr 1; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have s1 : ∑ x : ZMod d, ∑ _y : ZMod d, ‖r x‖ ^ 2 = (d : ℝ) * ∑ x : ZMod d, ‖r x‖ ^ 2 := by
      simp [Finset.sum_const, ZMod.card, Finset.mul_sum]
    have s2 : ∑ _x : ZMod d, ∑ y : ZMod d, ‖c y‖ ^ 2 = (d : ℝ) * ∑ y : ZMod d, ‖c y‖ ^ 2 := by
      simp [Finset.sum_const, ZMod.card]
    have s3 : ∑ x : ZMod d, ∑ y : ZMod d, 2 * (r x * om d (k * x * y) * star (c y)).re =
        2 * ∑ y : ZMod d, (Rhat y * star (c y)).re := by
      simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Complex.re_sum, ← Finset.sum_mul]
    rw [s1, s2, s3]
    simp only [N] at h_cross ⊢
    linarith
  let L : ℝ := (d : ℝ) + sqd d
  have hL : 0 < L := by positivity
  have hamgm : ∀ x y : ZMod d, 2 * L * (f x y * star (h x y)).re ≤ L ^ 2 * ‖f x y‖ ^ 2 + ‖h x y‖ ^ 2 := by
    intro x y
    have h0 : 0 ≤ ‖(L : ℂ) * f x y - h x y‖ ^ 2 := sq_nonneg _
    rw [complex_norm_sq_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, mul_pow] at h0
    have hre : ((L : ℂ) * f x y * star (h x y)).re = L * (f x y * star (h x y)).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hre] at h0
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ univ) => hamgm x y
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [h_inner] at hsum
  have hfinal : L * N ≤ L * (L * ∑ x : ZMod d, ∑ y : ZMod d, ‖f x y‖ ^ 2) := by
    nlinarith [hsum, h_norm]
  nlinarith

lemma k_zero_sos (d : ℕ) [Fact (Nat.Prime d)] (S : ZMod d → ZMod d → ℝ) :
    0 ≤ (d : ℝ) / 2 * (∑ x : ZMod d, (∑ y : ZMod d, S x y - (∑ x' : ZMod d, ∑ y' : ZMod d, S x' y') / (d : ℝ)) ^ 2 +
        ∑ y : ZMod d, (∑ x : ZMod d, S x y - (∑ x' : ZMod d, ∑ y' : ZMod d, S x' y') / (d : ℝ)) ^ 2) := by
  apply mul_nonneg (by positivity)
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma sum_sub_avg_sq (d : ℕ) [Fact (Nat.Prime d)] (u : ZMod d → ℝ) :
    ∑ x : ZMod d, (u x - (∑ x' : ZMod d, u x') / (d : ℝ)) ^ 2 =
      ∑ x : ZMod d, u x ^ 2 - (∑ x : ZMod d, u x) ^ 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set G := ∑ x : ZMod d, u x
  have hexp : ∀ x, (u x - G / (d : ℝ)) ^ 2 = u x ^ 2 - 2 * (G / (d : ℝ)) * u x + (G / (d : ℝ)) ^ 2 :=
    fun x => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma Mm_psd (d : ℕ) [Fact (Nat.Prime d)] (z : Vtx d → ℝ) : 0 ≤ ∑ u : Vtx d, ∑ v : Vtx d, z u * Mm d u v * z v := by
  have hd2 := two_le d
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hd1pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hM : ∑ u : Vtx d, ∑ v : Vtx d, z u * Mm d u v * z v =
      Tv d * ∑ u : Vtx d, z u ^ 2 - ∑ u : Vtx d, ∑ v : Vtx d, z u * Bm d u v * z v := by
    unfold Mm
    have hexp : ∀ u v, z u * ((if u = v then Tv d else 0) - Bm d u v) * z v =
        (if u = v then Tv d * z u ^ 2 else 0) - z u * Bm d u v * z v := by
      intro u v; split_ifs with h <;> [subst h; skip] <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  rw [hM, quad_B, Q1_eq, Q2_eq, Q3_eq]
  have hdiag : ∑ u : Vtx d, z u ^ 2 =
      (1 / (d : ℝ)) * ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y ^ 2 +
      (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d), ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 := by
    have h1 : (d : ℝ) * ∑ u : Vtx d, z u ^ 2 = ∑ k : ZMod d, ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      have hinner : ∀ x : ZMod d, (d : ℝ) * ∑ y : ZMod d, ∑ a : ZMod d, z (x, y, a) ^ 2 =
          ∑ y : ZMod d, ∑ k : ZMod d, ‖fk d z k x y‖ ^ 2 := by
        intro x; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => (parseval_self d z x y).symm
      simp_rw [hinner]
      calc ∑ x : ZMod d, ∑ y : ZMod d, ∑ k : ZMod d, ‖fk d z k x y‖ ^ 2
          = ∑ x : ZMod d, ∑ k : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hsplit := Finset.add_sum_erase univ
      (fun k : ZMod d => ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2) (mem_univ (0 : ZMod d))
    have h0 : ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z 0 x y‖ ^ 2 = ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [fk_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
    rw [h0] at hsplit
    rw [← hsplit] at h1
    field_simp
    linarith
  have hQ1 : ∑ x : ZMod d, ∑ y : ZMod d, (Sf d z x y ^ 2 - ∑ a : ZMod d, z (x, y, a) ^ 2) =
      (((d : ℝ) - 1) / (d : ℝ)) * ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y ^ 2 -
      (1 / (d : ℝ)) * ∑ k ∈ univ.erase (0 : ZMod d), ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 := by
    simp_rw [Finset.sum_sub_distrib]
    have hza : ∑ x : ZMod d, ∑ y : ZMod d, ∑ a : ZMod d, z (x, y, a) ^ 2 = ∑ u : Vtx d, z u ^ 2 := by
      simp only [Fintype.sum_prod_type]
    rw [hza, hdiag]
    field_simp
    ring
  rw [hdiag, hQ1]
  set G := ∑ u : Vtx d, z u
  have hG1 : ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y = G := by
    simp only [G, Sf, Fintype.sum_prod_type]
  have hG2 : ∑ y : ZMod d, ∑ x : ZMod d, Sf d z x y = G := by
    rw [Finset.sum_comm]; exact hG1
  set S2 := ∑ x : ZMod d, ∑ y : ZMod d, Sf d z x y ^ 2
  have hS2swap : ∑ y : ZMod d, ∑ x : ZMod d, Sf d z x y ^ 2 = S2 := Finset.sum_comm
  rw [hS2swap]
  set R2 := ∑ x : ZMod d, (∑ y : ZMod d, Sf d z x y) ^ 2
  set C2 := ∑ y : ZMod d, (∑ x : ZMod d, Sf d z x y) ^ 2
  have hR : 0 ≤ R2 - G ^ 2 / (d : ℝ) := by
    have := sum_sub_avg_sq d (fun x => ∑ y : ZMod d, Sf d z x y)
    rw [hG1] at this
    rw [← this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C2 - G ^ 2 / (d : ℝ) := by
    have := sum_sub_avg_sq d (fun y => ∑ x : ZMod d, Sf d z x y)
    rw [hG2] at this
    rw [← this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ ∑ k ∈ univ.erase (0 : ZMod d),
      (((d : ℝ) + sqd d) * ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 -
        (∑ x : ZMod d, ‖∑ y : ZMod d, fk d z k x y‖ ^ 2 +
          ∑ y : ZMod d, ‖∑ x : ZMod d, om d (k * x * y) * fk d z k x y‖ ^ 2)) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    linarith [k_ne_zero_bound d k hk0 (fk d z k)]
  have hFswap : ∀ k : ZMod d, ∑ y : ZMod d, ∑ x : ZMod d, ‖fk d z k x y‖ ^ 2 =
      ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2 := fun _ => Finset.sum_comm
  simp_rw [hFswap]
  set Fsum := ∑ k ∈ univ.erase (0 : ZMod d), ∑ x : ZMod d, ∑ y : ZMod d, ‖fk d z k x y‖ ^ 2
  set Rk := ∑ k ∈ univ.erase (0 : ZMod d), ∑ x : ZMod d, ‖∑ y : ZMod d, fk d z k x y‖ ^ 2
  set Ck := ∑ k ∈ univ.erase (0 : ZMod d), ∑ y : ZMod d, ‖∑ x : ZMod d, om d (k * x * y) * fk d z k x y‖ ^ 2
  have hK' : 0 ≤ ((d : ℝ) + sqd d) * Fsum - (Rk + Ck) := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hK
  simp only [Finset.sum_sub_distrib]
  have halg : Tv d * (1 / (d : ℝ) * S2 + 1 / (d : ℝ) * Fsum) -
      (G ^ 2 + c1 d * (((d : ℝ) - 1) / (d : ℝ) * S2 - 1 / (d : ℝ) * Fsum) +
        c2 d * (((d : ℝ) - 1) / (d : ℝ) * (R2 - S2) - 1 / (d : ℝ) * (Rk - Fsum)) +
        c2 d * (((d : ℝ) - 1) / (d : ℝ) * (C2 - S2) - 1 / (d : ℝ) * (Ck - Fsum))) =
      ((d : ℝ) / 2) * ((R2 - G ^ 2 / (d : ℝ)) + (C2 - G ^ 2 / (d : ℝ))) +
      ((d : ℝ) / (2 * ((d : ℝ) - 1))) * (((d : ℝ) + sqd d) * Fsum - (Rk + Ck)) := by
    unfold Tv c1 c2
    field_simp
    ring
  rw [halg]
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg hR hC)) (mul_nonneg (by positivity) hK')

lemma psd_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M X : ι → ι → ℝ)
    (hXsymm : ∀ u v, X u v = X v u)
    (hXpsd : ∀ z : ι → ℝ, 0 ≤ ∑ u, ∑ v, z u * X u v * z v)
    (hMpsd : ∀ z : ι → ℝ, 0 ≤ ∑ u, ∑ v, z u * M u v * z v) :
    0 ≤ ∑ u, ∑ v, M u v * X u v := by
  let A : Matrix ι ι ℝ := Matrix.of X
  have hAh : A.IsHermitian := by
    ext u v
    simp [A, hXsymm]
  have hApsd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAh fun z => ?_
    have hdot : star z ⬝ᵥ (A *ᵥ z) = ∑ u, ∑ v, z u * X u v * z v := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hdot]
    exact hXpsd z
  let U : Matrix ι ι ℝ := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec := hAh.spectral_theorem
  have hXeq : ∀ u v, X u v = ∑ i, hAh.eigenvalues i * (U u i * U v i) := by
    intro u v
    have h1 : A u v = (U * Matrix.diagonal hAh.eigenvalues * star U) u v := by
      have := congrArg (fun B : Matrix ι ι ℝ => B u v) hspec
      simpa [Unitary.conjStarAlgAut_apply, U] using this
    change A u v = _
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial]
    calc ∑ j, (∑ i, U u i * if i = j then hAh.eigenvalues i else 0) * U v j
        = ∑ j, (U u j * hAh.eigenvalues j) * U v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (mem_univ j) h
      _ = ∑ i, hAh.eigenvalues i * (U u i * U v i) := by
          refine Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ u, ∑ v, M u v * X u v =
      ∑ i, hAh.eigenvalues i * ∑ u, ∑ v, U u i * M u v * U v i := by
    calc ∑ u, ∑ v, M u v * X u v
        = ∑ u, ∑ v, ∑ i, M u v * (hAh.eigenvalues i * (U u i * U v i)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hXeq, Finset.mul_sum]
      _ = ∑ u, ∑ i, ∑ v, M u v * (hAh.eigenvalues i * (U u i * U v i)) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ i, ∑ u, ∑ v, M u v * (hAh.eigenvalues i * (U u i * U v i)) := Finset.sum_comm
      _ = ∑ i, hAh.eigenvalues i * ∑ u, ∑ v, U u i * M u v * U v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hApsd.eigenvalues_nonneg i) (hMpsd (fun u => U u i))

lemma dual_upper (d : ℕ) [Fact (Nat.Prime d)] (X : Vtx d → Vtx d → ℝ)
    (hXsymm : ∀ u v, X u v = X v u)
    (hXpsd : ∀ z : Vtx d → ℝ, 0 ≤ ∑ u, ∑ v, z u * X u v * z v)
    (hXtr : ∑ u : Vtx d, X u u = 1)
    (hXadj : ∀ u v, ((u.1 = v.1 ∧ u.2.2 ≠ v.2.2) ∨
      (u.2.1 = v.2.1 ∧ -(u.1 * u.2.1) - u.2.2 ≠ -(v.1 * v.2.1) - v.2.2)) → X u v = 0) :
    ∑ u : Vtx d, ∑ v : Vtx d, X u v ≤ Tv d := by
  have hnn : 0 ≤ ∑ u : Vtx d, ∑ v : Vtx d, Mm d u v * X u v :=
    psd_inner_nonneg (Mm d) X hXsymm hXpsd (Mm_psd d)
  have hexp : ∑ u : Vtx d, ∑ v : Vtx d, Mm d u v * X u v = Tv d - ∑ u : Vtx d, ∑ v : Vtx d, X u v := by
    unfold Mm
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [sum_B_X d X hXadj]
    congr 1
    have hdiag : ∑ u : Vtx d, ∑ v : Vtx d, (if u = v then Tv d else 0) * X u v = Tv d * ∑ u : Vtx d, X u u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (mem_univ u) h
    rw [hdiag, hXtr, mul_one]
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d _
  dsimp only
  constructor
  · refine ⟨Xm d, Xm_symm d, Xm_psd d, sum_diag d, ?_, ?_⟩
    · intro u v hadj
      rcases hadj with ⟨hx, ha⟩ | ⟨hy, hb⟩
      · by_cases hy : u.2.1 = v.2.1
        · exact Xm_edge_A1 d u v hx ha hy
        · exact Xm_edge_A2 d u v hx ha hy
      · by_cases hx : u.1 = v.1
        · have ha : u.2.2 ≠ v.2.2 := by
            intro heq; apply hb; rw [hx, hy, heq]
          exact Xm_edge_A1 d u v hx ha hy
        · exact Xm_edge_B d u v hy hx hb
    · exact (total_X d).symm
  · rintro t ⟨X, hsymm, hpsd, htr, hadj, rfl⟩
    exact dual_upper d X hsymm hpsd htr hadj
