import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/- Finite windows, their one-sided limit, and the geometric integral bound. -/
open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Anschluss

/-- A nonnegative correction cannot enlarge the deficit. -/
theorem deficit {n E : ℝ} (hn : 0 ≤ n) (hE : 0 ≤ E) (U : ℝ) :
    max (-(n * U + E)) 0 ≤ n * max (-U) 0 := by
  refine max_le ?_ (mul_nonneg hn (le_max_right _ _))
  have h := mul_le_mul_of_nonneg_left (le_max_left (-U) 0) hn
  rw [mul_neg] at h
  exact le_trans (neg_le_neg (le_add_of_nonneg_right hE)) h

/-- The finite estimate keeps the right endpoint. -/
theorem finiteWindow (f : ℕ → ℝ) (N : ℕ) :
    max (f 0) 0 ≤ (∑ j ∈ range N, max (f j - f (j+1)) 0) + max (f N) 0 := by
  refine max_le ?_ (add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (le_max_right _ _))
  have h := sum_le_sum (s := range N) fun j _ => le_max_left (f j - f (j+1)) 0
  rw [sum_range_sub' f] at h
  exact (sub_le_iff_le_add.mp h).trans (add_le_add_right (le_max_left _ _) _)

/-- No summability assumption. The right side in the extended cone may be infinite. -/
theorem oneSided (f : ℕ → ℝ) (lim : Tendsto f atTop (𝓝 0)) :
    ENNReal.ofReal (f 0) ≤ ∑' j, ENNReal.ofReal (f j - f (j+1)) := by
  have lim' := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := f 0)).sub lim)
  rw [sub_zero] at lim'
  apply le_of_tendsto lim'
  filter_upwards with n
  change ENNReal.ofReal (f 0 - f n) ≤ _
  rw [← sum_range_sub' f]
  have h := sum_le_sum (s := range n) fun j _ => le_max_left (f j - f (j+1)) 0
  have H := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)] at H
  simp [ENNReal.ofReal_max, -Finset.sum_sub_distrib] at H
  exact H.trans (ENNReal.sum_le_tsum (range n))

noncomputable def U (R : ℝ → ℝ) (x : ℝ) := R x - R (2*x)

theorem dyadic (R : ℝ → ℝ) (lim : Tendsto R atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (R x) ≤ ∑' j : ℕ, ENNReal.ofReal (U R (2^j*x)) := by
  have h := lim.comp ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).atTop_mul_const hx)
  simpa only [Function.comp_def, pow_zero, one_mul, pow_succ', mul_assoc, U] using
    oneSided (fun j => R (2^j*x)) h

/-- Tonelli after pointwise passage to the limit. The hypothesis 'scale'
    records the geometric bound for the dilated windows. -/
theorem geometricTransfer {μ : Measure ℝ} (R : ℝ → ℝ)
    (lim : Tendsto R atTop (𝓝 0)) (support : ∀ᵐ x ∂μ, 0 < x)
    {r : ℝ≥0∞}
    (meas : ∀ j : ℕ, AEMeasurable (fun x => ENNReal.ofReal (U R (2^j*x))) μ)
    (scale : ∀ j : ℕ, (∫⁻ x, ENNReal.ofReal (U R (2^j*x)) ∂μ)
      ≤ r^j * ∫⁻ x, ENNReal.ofReal (U R x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (R x) ∂μ) ≤
      (1-r)⁻¹ * ∫⁻ x, ENNReal.ofReal (U R x) ∂μ := by
  refine le_trans (b := ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (U R (2^j*x)) ∂μ)
    (lintegral_mono_ae (support.mono fun _ hx => dyadic R lim hx)) ?_
  rw [lintegral_tsum meas, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum scale


/-- A single dilation estimate, applied to all shifts, suffices. -/
theorem finiteTransfer {μ : Measure ℝ} (R : ℝ → ℝ)
    (lim : Tendsto R atTop (𝓝 0)) (support : ∀ᵐ x ∂μ, 0 < x)
    {r : ℝ≥0∞} (hr : r < 1)
    (meas : ∀ j : ℕ, AEMeasurable (fun x => ENNReal.ofReal (U R (2^j*x))) μ)
    (step : ∀ j : ℕ, (∫⁻ x, ENNReal.ofReal (U R (2^(j+1)*x)) ∂μ)
      ≤ r * ∫⁻ x, ENNReal.ofReal (U R (2^j*x)) ∂μ)
    (finite : (∫⁻ x, ENNReal.ofReal (U R x) ∂μ) < ⊤) :
    (∫⁻ x, ENNReal.ofReal (R x) ∂μ) < ⊤ := by
  refine lt_of_le_of_lt (geometricTransfer R lim support (r := r) meas ?_)
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr
      (ne_of_gt (tsub_pos_of_lt hr)))) finite)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' r, mul_assoc]
    exact (step j).trans (mul_le_mul_right ih r)

#print axioms finiteTransfer
#print axioms deficit
#print axioms finiteWindow
#print axioms oneSided
#print axioms dyadic
#print axioms geometricTransfer
end Anschluss
