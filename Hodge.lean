import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Anhang I, II, III und IX. Alle analytischen Voraussetzungen stehen
   in den Aussagen. Die Prüfung benötigt nur Mathlib. -/
namespace AndanteFenster
open Filter Set
open scoped Topology
noncomputable section

/-- Rationale Rechtecke einschließlich des Abstands zu beiden Streifenrändern. -/
structure Box where
  l : ℚ
  r : ℚ
  b : ℚ
  t : ℚ
  hl : (1:ℝ)/2 < l
  lr : l < r
  hr : (r:ℝ) < 1
  bt : b < t

def Box.inside (B : Box) (s : ℂ) : Prop :=
  B.l < s.re ∧ s.re < B.r ∧ B.b < s.im ∧ s.im < B.t

def Box.closed (B : Box) (s : ℂ) : Prop :=
  B.l ≤ s.re ∧ s.re ≤ B.r ∧ B.b ≤ s.im ∧ s.im ≤ B.t

theorem Box.cover (s : ℂ) (hl : 1/2 < s.re) (hr : s.re < 1) :
    ∃ B : Box, B.inside s := by
  obtain ⟨l, h, h'⟩ := exists_rat_btwn hl
  obtain ⟨r, k, k'⟩ := exists_rat_btwn hr
  obtain ⟨b, hb⟩ := exists_rat_lt s.im
  obtain ⟨t, ht⟩ := exists_rat_gt s.im
  have lr : l < r := by exact_mod_cast h'.trans k
  have bt : b < t := by exact_mod_cast hb.trans ht
  exact ⟨⟨l, r, b, t, h, lr, k', bt⟩, h', k, hb, ht⟩

/-- Die Funktion und die vier Messgrößen sind Daten, deren analytische Eigenschaften gesondert
    zu begründen sind. N zählt mit Vielfachheiten. -/
structure Data where
  f : ℂ → ℂ
  m : ℝ → ℂ → ℂ
  N : Box → ℕ
  Φ : Box → ℝ → ℝ
  E : Box → ℝ → ℝ

namespace Data
variable (D : Data)

def Rouche (B : Box) (τ : ℝ) : Prop :=
  ∀ s, B.closed s → ¬ B.inside s → ‖D.m τ s - D.f s‖ < ‖D.f s‖

def H1 : Prop :=
  ∀ B τ, 0 < τ → D.Rouche B τ → |D.Φ B τ - D.N B| ≤ D.E B τ

def H2 : Prop :=
  ∀ B, ∃ τ : ℝ, 0 < τ ∧ D.Rouche B τ ∧ D.Φ B τ + D.E B τ < 1

def Counts : Prop :=
  ∀ B, D.N B = 0 ↔ ∀ s, B.inside s → D.f s ≠ 0

def Regular : Prop :=
  ∀ B : Box, (∀ s, B.closed s → D.f s ≠ 0) →
    (∀ᶠ τ in 𝓝[>] (0:ℝ), D.Rouche B τ) ∧ Tendsto (D.E B) (𝓝[>] 0) (𝓝 0)

def Free : Prop := ∀ s : ℂ, 1/2 < s.re → s.re < 1 → D.f s ≠ 0

def Critical : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → D.f s = 0 → s.re = 1/2

theorem countZero (err : D.H1) (test : D.H2) (B : Box) : D.N B = 0 := by
  obtain ⟨τ, hτ, hR, h⟩ := test B
  have hl := (abs_le.mp (err B τ hτ hR)).1
  have ht : (D.N B : ℝ) < 1 := by linarith
  exact Nat.lt_one_iff.mp (by exact_mod_cast ht)

theorem free_of_H2 (count : D.Counts) (err : D.H1) (test : D.H2) : D.Free := by
  intro s hl hr
  obtain ⟨B, hs⟩ := Box.cover s hl hr
  exact (count B).mp (D.countZero err test B) s hs

/-- Die Kleinheit folgt pro Rechteck. Es wird keine globale Breite gewählt. -/
theorem H2_of_free (count : D.Counts) (err : D.H1) (reg : D.Regular)
    (free : D.Free) : D.H2 := by
  intro B
  have hz : ∀ s, B.closed s → D.f s ≠ 0 :=
    fun s hs => free s (B.hl.trans_le hs.1) (hs.2.1.trans_lt B.hr)
  have hc := (count B).mpr fun s hs => hz s ⟨hs.1.le, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.le⟩
  obtain ⟨hR, hE⟩ := reg B hz
  have hpos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin
  have hsmall := hE.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨τ, hτ, h, he⟩ := (hpos.and (hR.and hsmall)).exists
  refine ⟨τ, hτ, h, ?_⟩
  have hΦ := (abs_le.mp (err B τ hτ h)).2
  rw [hc, Nat.cast_zero, sub_zero] at hΦ
  linarith

theorem critical_of_H2 (count : D.Counts) (err : D.H1)
    (mirror : ∀ s : ℂ, 0 < s.re → s.re < 1/2 → D.f s = 0 → D.f (1-s) = 0)
    (test : D.H2) : D.Critical := by
  intro s hl hr h
  have free := D.free_of_H2 count err test
  rcases lt_trichotomy s.re (1/2) with hlt | heq | hgt
  · exfalso
    apply free (1-s) _ _ (mirror s hl hlt h) <;> rw [Complex.sub_re, Complex.one_re] <;> linarith
  · exact heq
  · exact (free s hgt hr h).elim

theorem critical_iff_H2 (count : D.Counts) (err : D.H1) (reg : D.Regular)
    (mirror : ∀ s : ℂ, 0 < s.re → s.re < 1/2 → D.f s = 0 → D.f (1-s) = 0) :
    D.Critical ↔ D.H2 := by
  refine ⟨?_, D.critical_of_H2 count err mirror⟩
  intro crit
  apply D.H2_of_free count err reg
  intro s hl hr h
  exact hl.ne' (crit s (by linarith) hr h)
end Data

/-- Anhang IV. Der Zeugenraum darf von der Skala abhängen. -/
theorem incompatible {S : Type*} {W : S → Type*} (F : Filter S)
    (excess : S → Prop) (A : ∀ s, Set (W s)) (G : ∀ s, W s → ℝ) (B : ℝ)
    (often : ∃ᶠ s in F, excess s)
    (upper : ∀ᶠ s in F, excess s → ∀ w ∈ A s, G s w ≤ B)
    (lower : ∀ R : ℝ, ∀ᶠ s in F, ∃ w ∈ A s, R ≤ G s w) : False := by
  obtain ⟨s, hs, hu, w, hw, h⟩ :=
    (often.and_eventually (upper.and (lower (B+1)))).exists
  exact (not_lt_of_ge (h.trans (hu hs w hw))) (by linarith)

/-- Anhang IX. Numerisches Intervall und analytischer Fehler sind getrennte Eingaben. -/
theorem fluxThree {N : ℕ} {Φ : ℝ}
    (computed : |Φ - 2.998920316578| ≤ 5 / 10^13)
    (bound : |Φ - N| ≤ 34.9 * (1/80)^2) :
    (2.9934 < (N:ℝ) ∧ (N:ℝ) < 3.0044) ∧ N = 3 := by
  rcases abs_le.mp computed with ⟨a, b⟩
  rcases abs_le.mp bound with ⟨c, d⟩
  have x : 2.9934 < (N:ℝ) := by linarith
  have y : (N:ℝ) < 3.0044 := by linarith
  have lo : (2:ℝ) < N := by linarith
  have hi : (N:ℝ) < 4 := by linarith
  have lo' : 2 < N := by exact_mod_cast lo
  have hi' : N < 4 := by exact_mod_cast hi
  exact ⟨⟨x, y⟩, le_antisymm (Nat.le_of_lt_succ hi') (Nat.succ_le_of_lt lo')⟩

namespace EM

def rising (s : ℂ) : ℂ := ∏ j ∈ Finset.range 10, (s + (j:ℂ))

theorem rectangle (s : ℂ) (hx : s.re ∈ Icc (1/4) (3/4)) (hy : s.im ∈ Icc 0 30) :
    ‖s - 1‖ ≤ 31 ∧ ‖rising s‖ ≤ 32^10 := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have iy := mul_le_mul hy2 hy2 hy1 (by norm_num)
  constructor
  · have hs : ‖s-1‖ ^ 2 ≤ 31^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, sub_zero]
      nlinarith
    nlinarith
  · unfold rising
    rw [norm_prod]
    refine le_trans (b := ∏ _j ∈ Finset.range 10, (32:ℝ)) ?_ (by simp)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j hj
    have hj' : (j:ℝ) < 10 := by exact_mod_cast Finset.mem_range.mp hj
    have hs : ‖s + (j:ℂ)‖ ^ 2 ≤ 32^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.natCast_re, Complex.natCast_im, add_zero]
      have h : 0 ≤ s.re + (j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have h' : s.re + (j:ℝ) ≤ 11 := by linarith
      linarith [mul_le_mul h' h' h (by norm_num)]
    nlinarith

def majorant (s : ℂ) (B : ℝ) : ℝ :=
  ‖s-1‖ * ‖rising s‖ * B / ((Nat.factorial 10 : ℝ) * (s.re + 9) * (256:ℝ)^(s.re + 9))

def taylor : ℝ := 8300 * 21 * 3^36 / (Nat.factorial 36 : ℝ)

theorem budget (s : ℂ) (hx : s.re ∈ Icc (1/4) (3/4)) (hy : s.im ∈ Icc 0 30)
    (B : ℝ) (hB : B ≤ 28) : majorant s B + taylor < 2 / 10^12 := by
  obtain ⟨a, b⟩ := rectangle s hx hy
  have num : ‖s-1‖ * ‖rising s‖ * B ≤ 31 * 32^10 * 28 := by
    refine le_trans (mul_le_mul_of_nonneg_left hB (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul a b (norm_nonneg _) (by norm_num)) (by norm_num)
  have y : (9:ℝ) ≤ s.re + 9 := by linarith [hx.1]
  have z : (256:ℝ)^9 * 4 ≤ (256:ℝ)^(s.re + 9) := by
    have root : (4:ℝ) ≤ (256:ℝ)^((1:ℝ)/4) := by
      calc
        (4:ℝ) = ((4:ℝ)^4)^((1:ℝ)/4) := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    calc
      _ ≤ (256:ℝ)^9 * (256:ℝ)^((1:ℝ)/4) := by gcongr
      _ = (256:ℝ)^((9:ℝ) + 1/4) := by rw [Real.rpow_add (by norm_num)] ; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hx.1])
  have den := mul_le_mul
    (mul_le_mul_of_nonneg_left y (show 0 ≤ (Nat.factorial 10:ℝ) by positivity))
    z (by norm_num) (by have h : 0 < s.re + 9 := by linarith
                        positivity)
  have bnd := div_le_div₀ (by norm_num) num (by norm_num [Nat.factorial]) den
  exact lt_of_le_of_lt (add_le_add_left bnd taylor) (by norm_num [taylor, Nat.factorial])

theorem combined {s F T L : ℂ} (hx : s.re ∈ Icc (1/4) (3/4)) (hy : s.im ∈ Icc 0 30)
    (B : ℝ) (hB : B ≤ 28) (em : ‖F - T‖ ≤ majorant s B)
    (localTaylor : ‖T - L‖ ≤ taylor) :
    ‖F - L‖ < 2 / 10^12 := by
  refine lt_of_le_of_lt ?_ (budget s hx hy B hB)
  calc
    ‖F - L‖ = ‖(F - T) + (T - L)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add em localTaylor)

/-- Eine mitgeführte Multiplikation ändert auch den Approximanten. -/
theorem carried {F L : ℂ} (P : ℂ) {ε : ℝ} (h : ‖F-L‖ ≤ ε) :
    ‖P*F - P*L‖ ≤ ‖P‖ * ε := by
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

def quadratic (a c : ℝ) : ℝ := 1 - 2*a*c + a^2

/-- Wert von P(257^(1/2-s)) am linken unteren Eckpunkt s = 1/4. -/
def factor257 (c : ℝ) : ℝ :=
  quadratic ((257:ℝ)^((1:ℝ)/5) * (257:ℝ)^((1:ℝ)/4)) c *
  quadratic ((257:ℝ)^(-(1:ℝ)/5) * (257:ℝ)^((1:ℝ)/4)) c

theorem large257 {c : ℝ} (hc : c ≤ 1) : 9/4 ≤ factor257 c := by
  have ht : (5:ℝ)/4 < (257:ℝ)^((1:ℝ)/20) := by
    apply lt_of_pow_lt_pow_left₀ 20 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 257)]
    norm_num
  have ha : (7:ℝ) ≤ (257:ℝ)^((1:ℝ)/5) * (257:ℝ)^((1:ℝ)/4) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 257)]
    have h := pow_le_pow_left₀ (by norm_num) ht.le 9
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 257)] at h
    convert le_trans (show (7:ℝ) ≤ (5/4:ℝ)^9 by norm_num) h using 2
    norm_num
  have hb : (5:ℝ)/4 ≤ (257:ℝ)^(-(1:ℝ)/5) * (257:ℝ)^((1:ℝ)/4) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 257)]
    convert ht.le using 2
    norm_num
  have A : ∀ a : ℝ, 7 ≤ a → 36 ≤ quadratic a c := by
    intro a h
    unfold quadratic
    nlinarith
  have B : ∀ b : ℝ, 5/4 ≤ b → 1/16 ≤ quadratic b c := by
    intro b h
    unfold quadratic
    nlinarith
  exact le_trans (by norm_num : (9:ℝ)/4 ≤ 36*(1/16))
    (mul_le_mul (A _ ha) (B _ hb) (by norm_num) (by linarith [A _ ha]))

theorem failure257 {c : ℝ} (hc : c ≤ 1) {F L : ℂ} (hF : 0.414 < ‖F‖)
    (approx : ‖F - L‖ < 2 / 10^12) :
    1/2 < ‖(factor257 c : ℂ) * F - L‖ := by
  have hp := large257 hc
  have lower := norm_sub_norm_le ((factor257 c : ℂ) * F) L
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at lower
  have upper := norm_sub_norm_le L F
  rw [norm_sub_rev] at upper
  nlinarith
end EM

namespace Window

/-- t ∈ [0,1] parametrisiert die ganze Verbindungsstrecke. -/
def mix (t a b : ℝ) : ℝ := (1-t)*a + t*b

def hinge (a x : ℝ) : ℝ := max (x-a) 0

def sameSide (a x y : ℝ) : Prop := (x ≤ a ∧ y ≤ a) ∨ (a ≤ x ∧ a ≤ y)

def tent (r x : ℝ) : ℝ := hinge r x - (1+r)*hinge 1 x + r*hinge (1/r) x

theorem affine {a x y t : ℝ} (ht : t ∈ Icc 0 1) (h : sameSide a x y) :
    hinge a (mix t x y) = mix t (hinge a x) (hinge a y) := by
  have hp := sub_nonneg.mpr ht.2
  unfold hinge mix
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have H : (1-t)*x + t*y - a ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy ht.1]
    rw [max_eq_right H, max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
    ring
  · have H : 0 ≤ (1-t)*x + t*y - a := by
      linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy ht.1]
    rw [max_eq_left H, max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    ring

theorem convexHinge (a x y : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    hinge a (mix t x y) ≤ mix t (hinge a x) (hinge a y) := by
  have hp := sub_nonneg.mpr ht.2
  unfold hinge mix
  apply max_le
  · linarith [mul_le_mul_of_nonneg_left (le_max_left (x-a) 0) hp,
      mul_le_mul_of_nonneg_left (le_max_left (y-a) 0) ht.1]
  · exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg ht.1 (le_max_right _ _))

/-- Auch bei einer inneren Spitze ist der negative Beitrag konvex. -/
theorem atom {r x y t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 1)
    (enter : sameSide r x y) (leave : sameSide (1/r) x y) :
    mix t (tent r x) (tent r y) ≤ tent r (mix t x y) := by
  unfold tent
  rw [affine ht enter, affine ht leave]
  have h := mul_le_mul_of_nonneg_left (convexHinge 1 x y ht) (show 0 ≤ 1+r by linarith)
  unfold mix at *
  linarith

def deficit {ι : Type*} (I : Finset ι) (w n : ι → ℝ) (r A x : ℝ) : ℝ :=
  A*x - ∑ i ∈ I, w i * tent r (x/n i)

/-- Eine endliche Summe nichtnegativ gewichteter Atome genügt auf einem Kompaktum. -/
theorem chord {ι : Type*} (I : Finset ι) (w n : ι → ℝ) (A : ℝ)
    {r x y t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 1)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (enter : ∀ i ∈ I, sameSide r (x/n i) (y/n i))
    (leave : ∀ i ∈ I, sameSide (1/r) (x/n i) (y/n i)) :
    deficit I w n r A (mix t x y) ≤ mix t (deficit I w n r A x) (deficit I w n r A y) := by
  have h : (∑ i ∈ I, ((1-t)*(w i*tent r (x/n i)) + t*(w i*tent r (y/n i))))
      ≤ ∑ i ∈ I, w i * tent r (mix t x y / n i) := by
    apply Finset.sum_le_sum
    intro i hi
    have H := mul_le_mul_of_nonneg_left (atom hr ht (enter i hi) (leave i hi)) (hw i hi)
    have hmix : mix t x y / n i = mix t (x/n i) (y/n i) := by unfold mix; ring
    rw [hmix]
    convert H using 1
    unfold mix
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  unfold deficit mix at *
  linarith
end Window

namespace EM

/-- B₁₀ in der expliziten Normalisierung von Anhang IX. -/
def B10 (v : ℝ) : ℝ := v^10 - 5*v^9 + 15/2*v^8 - 7*v^6 + 5*v^4 - 3/2*v^2 + 5/66

theorem B10_bound (v : ℝ) (hv : v ∈ Icc 0 1) : |B10 v| ≤ 28 := by
  have p (j : ℕ) : 0 ≤ v^j ∧ v^j ≤ 1 :=
    ⟨pow_nonneg hv.1 _, (pow_le_pow_left₀ hv.1 hv.2 _).trans (by rw [one_pow])⟩
  unfold B10
  apply abs_le.mpr
  constructor <;> linarith [(p 2).1,(p 2).2,(p 4).1,(p 4).2,(p 6).1,(p 6).2,
    (p 8).1,(p 8).2,(p 9).1,(p 9).2,(p 10).1,(p 10).2]

theorem corner {F T L : ℂ} {c : ℝ} (hc : c ≤ 1) (hF : 0.414 < ‖F‖)
    (em : ‖F - T‖ ≤ majorant ((1:ℂ)/4) 28) (localTaylor : ‖T - L‖ ≤ taylor) :
    ‖F - L‖ < 2 / 10^12 ∧ 1/2 < ‖(factor257 c : ℂ)*F - L‖ := by
  have small := combined (by norm_num [Complex.div_re, Complex.normSq_apply])
    (by norm_num [Complex.div_im, Complex.normSq_apply]) 28 le_rfl em localTaylor
  exact ⟨small, failure257 hc hF small⟩
end EM

#print axioms Box.cover
#print axioms Data.countZero
#print axioms Data.free_of_H2
#print axioms Data.H2_of_free
#print axioms Data.critical_of_H2
#print axioms Data.critical_iff_H2
#print axioms incompatible
#print axioms fluxThree
#print axioms EM.rectangle
#print axioms EM.budget
#print axioms EM.combined
#print axioms EM.carried
#print axioms EM.large257
#print axioms EM.failure257
#print axioms EM.B10_bound
#print axioms EM.corner
#print axioms Window.affine
#print axioms Window.convexHinge
#print axioms Window.atom
#print axioms Window.chord

end
end AndanteFenster
