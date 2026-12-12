import CannasHarness.Chapter05ActualChordGenerating
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05NegativeChordDifferential

/-- Native smoothness AT a genuine noncolliding pair, using the exact
historical author-corrected negative-chord supplier. -/
theorem negativeChord_contDiffAt (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ) (hn : χ p.1 ≠ χ p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ch05NegativeChord χ q.1 q.2) p := by
  have ho : IsOpen {q : ℝ × ℝ | χ q.1 ≠ χ q.2} :=
    (isClosed_eq (hχ.continuous.comp continuous_fst) (hχ.continuous.comp continuous_snd)).isOpen_compl
  exact (ch05NegativeChord_smoothOn χ hχ).contDiffAt (ho.mem_nhds hn)

/-- Full native differential, obtained from the TWO verified original
partial derivatives and actual differentiability, not postulated as a
generating covector. Valid at every genuine noncolliding pair. -/
theorem negativeChord_fderiv_formula (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ) (hn : χ p.1 ≠ χ p.2) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => ch05NegativeChord χ q.1 q.2) p v =
      ch05ChordComponent χ p.1 p.2 (deriv χ p.1) * v.1 -
        ch05ChordComponent χ p.1 p.2 (deriv χ p.2) * v.2 := by
  let S : ℝ × ℝ → ℝ := fun q => ch05NegativeChord χ q.1 q.2
  have hd : HasFDerivAt S (fderiv ℝ S p) p :=
    ((negativeChord_contDiffAt χ hχ p hn).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun t : ℝ => (t, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 := by
    convert! (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1) using 1
  have hj : HasFDerivAt (fun t : ℝ => (p.1, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2) using 1
  have hl : HasDerivAt (fun t => ch05NegativeChord χ t p.2) (fderiv ℝ S p (1, 0)) p.1 := by
    have hd' : HasFDerivAt S (fderiv ℝ S p) ((fun t : ℝ => (t, p.2)) p.1) := hd
    exact hd'.comp_hasDerivAt p.1 (hasFDerivAt_iff_hasDerivAt.mp hi)
  have hr : HasDerivAt (fun t => ch05NegativeChord χ p.1 t) (fderiv ℝ S p (0, 1)) p.2 := by
    have hd' : HasFDerivAt S (fderiv ℝ S p) ((fun t : ℝ => (p.1, t)) p.2) := hd
    exact hd'.comp_hasDerivAt p.2 (hasFDerivAt_iff_hasDerivAt.mp hj)
  have h₁ : fderiv ℝ S p (1, 0) = ch05ChordComponent χ p.1 p.2 (deriv χ p.1) :=
    hl.unique (ch05NegativeChord_hasDerivAt_left χ p.1 p.2 _ (hχ.differentiable (by simp) _).hasDerivAt hn)
  have h₂ : fderiv ℝ S p (0, 1) = -ch05ChordComponent χ p.1 p.2 (deriv χ p.2) :=
    hr.unique (ch05NegativeChord_hasDerivAt_right χ p.1 p.2 _ (hχ.differentiable (by simp) _).hasDerivAt hn)
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  change fderiv ℝ S p v = _
  calc
    fderiv ℝ S p v = fderiv ℝ S p (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg _ hv
    _ = v.1 * fderiv ℝ S p (1, 0) + v.2 * fderiv ℝ S p (0, 1) := by
      rw [map_add, map_smul, map_smul]; rfl
    _ = _ := by rw [h₁, h₂]; ring

#print axioms negativeChord_contDiffAt
#print axioms negativeChord_fderiv_formula
end CannasHarness.Smooth.Ch05NegativeChordDifferential
