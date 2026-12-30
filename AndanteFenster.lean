import Hodge
import Anschluss

/- Gemeinsame Schnittstelle für das Fenster im Anhang und die dyadische Fortsetzung. -/
namespace AndanteFenster
open Set Window
noncomputable section

/-- Nur Fehlsummen werden erfasst. Eine nichtnegative Zusatzmasse in der
    gezählten Größe verringert das Defizit auch zwischen den Messstellen. -/
theorem combinedWindow {ι : Type*} (I : Finset ι) (w n : ι → ℝ) (A : ℝ)
    {r x y t m E X Y : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 1)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (enter : ∀ i ∈ I, sameSide r (x/n i) (y/n i))
    (leave : ∀ i ∈ I, sameSide (1/r) (x/n i) (y/n i))
    (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hx : Window.deficit I w n r A x ≤ X)
    (hy : Window.deficit I w n r A y ≤ Y) :
    max (m * Window.deficit I w n r A (mix t x y) - E) 0 ≤
      m * max (mix t X Y) 0 := by
  have B := Window.chord I w n A hr ht hw enter leave
  have C : Window.deficit I w n r A (mix t x y) ≤ mix t X Y := by
    refine B.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)
  have D := Anschluss.deficit hm hE (-(Window.deficit I w n r A (mix t x y)))
  rw [mul_neg, neg_add, neg_neg, neg_neg, ← sub_eq_add_neg] at D
  exact D.trans (mul_le_mul_of_nonneg_left (max_le_max_right 0 C) hm)
#print axioms combinedWindow
end
end AndanteFenster
