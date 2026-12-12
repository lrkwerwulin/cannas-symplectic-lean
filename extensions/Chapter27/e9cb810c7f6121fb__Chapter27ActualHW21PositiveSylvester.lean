import CannasHarness.Chapter28ActualPositiveMetricEigenbasis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Abel

/-!
# The actual Sylvester derivative on finite-dimensional real endomorphisms

Both left and right operators may have their own eigenbasis. The scalar
coefficient for the (i,j) entry is the sum of their true eigenvalues.
This gives the inverse derivative of the literal square map, and also
uniqueness of positive-spectrum square roots.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2500000

noncomputable section
open Function Module
open scoped ContDiff RightActions

namespace CannasHarness.Smooth.Ch27HW21PositivePolar
open CannasHarness.Chapter28ActualPositiveMetricEigenbasis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev End (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

/-- The actual continuous linear map H ↦ S H + H T. -/
def hw21Sylvester (S T : End E) : End (End E) :=
  (ContinuousLinearMap.mul ℝ (End E) S) + (ContinuousLinearMap.mul ℝ (End E)).flip T

theorem hw21Sylvester_apply (S T H : End E) : hw21Sylvester S T H = S * H + H * T := rfl

/-- The operator has a real eigenbasis with every actual eigenvalue positive. -/
def hw21PositiveSpectrum (T : End E) : Prop :=
  ∃ (ι : Type) (b : Basis ι ℝ E) (r : ι → ℝ),
    (∀ i, 0 < r i) ∧ ∀ i, T (b i) = r i • b i

theorem hw21PositiveSpectrum_of_positiveMetric [FiniteDimensional ℝ E] (g : LinearMap.BilinForm ℝ E) (T : End E)
    (hSym : ∀ x y, g x y = g y x) (hPos : ∀ x, x ≠ 0 → 0 < g x x)
    (hAdj : ∀ x y, g (T x) y = g x (T y)) (hT : ∀ x, x ≠ 0 → 0 < g (T x) x) :
    hw21PositiveSpectrum T := by
  obtain ⟨ι,b,_,r,hr,hb⟩ := exists_actualPositiveMetric_eigenbasis g T.toLinearMap hSym hPos hAdj hT
  exact ⟨ι,b,r,hr,hb⟩

/-- Entrywise calculation in independent domain and range eigenbases.
No common basis, orthogonality, simplicity, or root-choice hypothesis
is needed. This is injective on the full endomorphism space. -/
theorem hw21Sylvester_injective (S T : End E)
    (hS : hw21PositiveSpectrum S) (hT : hw21PositiveSpectrum T) :
    Injective (hw21Sylvester S T) := by
  classical
  obtain ⟨ι,b,s,hs,hb⟩ := hS
  obtain ⟨κ,c,t,ht,hc⟩ := hT
  have hcoord (x : E) (i : ι) : b.coord i (S x) = s i * b.coord i x := by
    have he : (b.coord i).comp S.toLinearMap = s i • b.coord i := by
      apply b.ext
      intro j
      change b.coord i (S (b j)) = s i * b.coord i (b j)
      by_cases h : j = i
      · subst j
        rw [hb, map_smul, smul_eq_mul]
      · rw [hb, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self_apply,
          if_neg h, mul_zero, mul_zero]
    exact DFunLike.congr_fun he x
  intro A B hAB
  let K := A - B
  have hk : hw21Sylvester S T K = 0 := by
    rw [map_sub, hAB, sub_self]
  have hK : K.toLinearMap = 0 := by
    apply c.ext
    intro j
    change K (c j) = 0
    apply b.ext_elem
    intro i
    have h := congrArg (fun H : End E => b.coord i (H (c j))) hk
    change b.coord i (S (K (c j)) + K (T (c j))) = b.coord i 0 at h
    rw [map_add, hcoord, hc, map_smul, map_smul, smul_eq_mul, map_zero, ← add_mul] at h
    change b.coord i (K (c j)) = b.coord i 0
    simpa only [map_zero] using (mul_eq_zero.mp h).resolve_left (add_pos (hs i) (ht j)).ne'
  have hz : K = 0 := by
    ext x
    exact DFunLike.congr_fun hK x
  exact sub_eq_zero.mp hz

/-- Finite dimensionality upgrades the literal Sylvester map to an
actual continuous equivalence with its continuous inverse. -/
def hw21SylvesterEquiv [FiniteDimensional ℝ E] (S T : End E)
    (hS : hw21PositiveSpectrum S) (hT : hw21PositiveSpectrum T) :
    End E ≃L[ℝ] End E :=
  (LinearEquiv.ofInjectiveEndo (hw21Sylvester S T).toLinearMap
    (hw21Sylvester_injective S T hS hT)).toContinuousLinearEquiv

theorem hw21SylvesterEquiv_coe [FiniteDimensional ℝ E] (S T : End E)
    (hS : hw21PositiveSpectrum S) (hT : hw21PositiveSpectrum T) :
    (hw21SylvesterEquiv S T hS hT : End (End E)) = hw21Sylvester S T := by
  ext x y
  rfl

def hw21Square (S : End E) : End E := S * S

theorem hw21Square_smooth : ContDiff ℝ ∞ (hw21Square : End E → End E) :=
  contDiff_id.mul contDiff_id

theorem hw21Square_hasFDerivAt (S : End E) :
    HasFDerivAt hw21Square (hw21Sylvester S S) S := by
  have hi : HasFDerivAt (id : End E → End E) (ContinuousLinearMap.id ℝ (End E)) S :=
    hasFDerivAt_id S
  have he : S • ContinuousLinearMap.id ℝ (End E) +
      ContinuousLinearMap.id ℝ (End E) <• S = hw21Sylvester S S := by
    ext x y
    rfl
  exact he ▸ hi.mul' hi

/-- Two square roots with strictly positive real spectra agree, even
if those spectra were established using different metrics. -/
theorem hw21Square_inj_of_positiveSpectrum {S T : End E}
    (hS : hw21PositiveSpectrum S) (hT : hw21PositiveSpectrum T)
    (h : hw21Square S = hw21Square T) : S = T := by
  have hz : hw21Sylvester S T (S - T) = hw21Sylvester S T 0 := by
    rw [map_zero, hw21Sylvester_apply, mul_sub, sub_mul]
    change S * S = T * T at h
    rw [h]
    abel
  exact sub_eq_zero.mp (hw21Sylvester_injective S T hS hT hz)

#print axioms hw21PositiveSpectrum_of_positiveMetric
#print axioms hw21Sylvester_injective
#print axioms hw21SylvesterEquiv
#print axioms hw21Square_hasFDerivAt
#print axioms hw21Square_inj_of_positiveSpectrum
end CannasHarness.Smooth.Ch27HW21PositivePolar
