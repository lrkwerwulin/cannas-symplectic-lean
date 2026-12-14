import CannasHarness.Chapter28ActualNativeMoserInverseField
import CannasHarness.Chapter30ActualLiouvilleTopWedge

/-! Exact physical-clock tangency and action covariance of the
genuine inverse contraction, independent of any supposed flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3050000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open Ch30ActualTopWedge

variable {F Q : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Q] [ChartedSpace (F×ℝ) Q] [FiniteDimensional ℝ F]
local notation "VM" => (F×ℝ)
local notation "IE" => 𝓘(ℝ,VM)

/-- The physical clock is not the Moser clock. The native signed field
has zero physical clock component, because the actual contraction
against the orbit direction is +dt and the primitive is horizontal. -/
theorem actual_native_moser_inverse_zero_physical_clock
    (P : ℝ→Form VM Q 2) (lam : Form VM Q 1) (s : ℝ) (x : Q) (X : VM)
    (hND : actualNativeComparisonPointRadicalZero (P s) x)
    (hX : ∀ v : VM,Form.eval₂ (P s) x X v=v.2)
    (hLam : Form.eval₁ lam x X=0) :
    (actualNativeMoserInverseField P lam s x).2=0 := by
  let Y := actualNativeMoserInverseField P lam s x
  have hY : Form.eval₂ (P s) x Y X=0 := by
    rw [actualNativeMoserInverseField_contraction_eval P lam s x hND,hLam,neg_zero]
  let B := actualAlternatingTwoBilin (V:=VM) ((P s x).toAlternatingMap)
  have hB : B.IsAlt := actual_alternating_two_bilin_isAlt _
  have h := hB.neg_eq Y X
  change -Form.eval₂ (P s) x Y X=Form.eval₂ (P s) x X Y at h
  rw [hY,neg_zero,hX] at h
  exact h.symm

/-- Covariance is deduced from the actual equality of the full forms
and surjectivity of the actual action differential, not postulated
for the normed-space inverse API. -/
theorem actual_native_moser_inverse_covariant_of_pullbacks
    (P : ℝ→Form VM Q 2) (lam : Form VM Q 1) (s : ℝ) (x : Q) (f : Q→Q)
    (hA : Form.pullback (E:=VM) f (P s)=P s) (hLam : Form.pullback (E:=VM) f lam=lam)
    (hx : actualNativeComparisonPointRadicalZero (P s) x)
    (hy : actualNativeComparisonPointRadicalZero (P s) (f x))
    (hSur : Surjective (show VM→L[ℝ]VM from mfderiv IE IE f x)) :
    (show VM→L[ℝ]VM from mfderiv IE IE f x) (actualNativeMoserInverseField P lam s x)=
      actualNativeMoserInverseField P lam s (f x) := by
  let D : VM→L[ℝ]VM := mfderiv IE IE f x
  let U := actualNativeMoserInverseField P lam s x
  let V := actualNativeMoserInverseField P lam s (f x)
  have hV : ∀ v : VM, Form.eval₂ (P s) (f x) (D U) v=Form.eval₂ (P s) (f x) V v := by
    intro v
    obtain ⟨u,rfl⟩ := hSur v
    have hB := congrArg (fun A : Form VM Q 2=>Form.eval₂ A x U u) hA
    have hL := congrArg (fun A : Form VM Q 1=>Form.eval₁ A x u) hLam
    change P s (f x) (fun i=>D (![U,u] i))=Form.eval₂ (P s) x U u at hB
    change lam (f x) (fun i=>D (![u] i))=Form.eval₁ lam x u at hL
    have hT : (fun i=>D (![U,u] i))=(![D U,D u]:Fin 2→VM) := by
      funext i
      fin_cases i <;> rfl
    have hO : (fun i=>D (![u] i))=(![D u]:Fin 1→VM) := by
      funext i
      fin_cases i
      rfl
    rw [hT] at hB
    rw [hO] at hL
    calc
      _=Form.eval₂ (P s) x U u := hB
      _= -Form.eval₁ lam x u := actualNativeMoserInverseField_contraction_eval P lam s x hx u
      _= -Form.eval₁ lam (f x) (D u) := congrArg Neg.neg hL.symm
      _= _ := (actualNativeMoserInverseField_contraction_eval P lam s (f x) hy (D u)).symm
  have hZero : D U-V=0 := by
    apply hy
    intro v
    let B := actualAlternatingTwoBilin (V:=VM) ((P s (f x)).toAlternatingMap)
    change B (D U-V) v=0
    rw [B.sub_left]
    change Form.eval₂ (P s) (f x) (D U) v-Form.eval₂ (P s) (f x) V v=0
    rw [hV,sub_self]
  exact sub_eq_zero.mp hZero

#print axioms actual_native_moser_inverse_zero_physical_clock
#print axioms actual_native_moser_inverse_covariant_of_pullbacks
end CannasHarness.Smooth.Ch30ActualFullSignedBand
