import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualHamiltonPivots
import CannasHarness.CodexAIGCChapter29NativeHirzebruchPolygon

/-! The residual compact torus on the actual native symplectic
Hirzebruch quotient is Hamiltonian. The precise normalized moment
image is the literal printed trapezoid, not a new classification. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "V" => HirzPivotParams
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

private theorem hirzResidualAmbientComponent_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (hirzResidualAmbientComponent a b) := by
  let L := hirzPairingDual a b
  have h := L.contDiff.comp hirzResidualAmbientCoords_contDiff
  exact contDiff_const.mul h

private theorem hirzResidualMoment_scalar_contMDiff (n : ℕ) (X : HirzLieModel) :
    ContMDiff Iₚ Iᵣ ∞ (fun q ↦ hirzResidualMoment n q X) :=
  (ContinuousLinearMap.apply ℝ ℝ X).contDiff.contMDiff.comp (hirzResidualMoment_contMDiff n)

theorem hirzResidual_hamiltonian_on_pivot (n : ℕ) (a b : ℝ) (i j : Fin 2) (u v : V) :
    mfderiv Iₚ Iᵣ (fun q ↦ hirzResidualMoment n q (hirzTorusAngleEquiv (a,b)))
      (hirzPivotClass n i j u) (mfderiv Iₚ Iₚ (hirzPivotClass n i j) u v) =
    Form.eval₂ (hirzIntrinsicReducedForm n) (hirzPivotClass n i j u)
      ((hirzResidualNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) (hirzPivotClass n i j u))
      (mfderiv Iₚ Iₚ (hirzPivotClass n i j) u v) := by
  let X := hirzTorusAngleEquiv (a,b)
  let Q : HirzQuotient n → ℝ := fun q ↦ hirzResidualMoment n q X
  let A := hirzResidualAmbientComponent a b
  let s := hirzPivotClass n i j
  let S : V → HirzAmbient := fun p ↦ (hirzPivotLevel n i j p).val
  have he : Q ∘ s = A ∘ S := funext (fun p ↦
    hirzResidualMoment_class_component n a b (hirzPivotLevel n i j p))
  have hs := ((hirzPivotClass_contMDiff n i j).mdifferentiable (by simp)) u
  have hQ := ((hirzResidualMoment_scalar_contMDiff n X).mdifferentiable (by simp)) (s u)
  have hS := ((hirzPivotLevel_contMDiff n i j).mdifferentiable (by simp)) u
  have hA := ((hirzResidualAmbientComponent_contDiff a b).contMDiff.mdifferentiable (by simp)) (S u)
  have hd₁ := mfderiv_comp u hQ hs
  have hd₂ := mfderiv_comp u hA hS
  have h : (mfderiv Iₚ Iᵣ Q (s u)).comp (mfderiv Iₚ Iₚ s u) =
      (mfderiv Iₐ Iᵣ A (S u)).comp (mfderiv Iₚ Iₐ S u) := by
    change mfderiv Iₚ Iᵣ (Q ∘ s) u = _ at hd₁
    rw [he] at hd₁
    exact hd₁.symm.trans hd₂
  have hD := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) h
  change mfderiv Iₚ Iᵣ Q (s u) (mfderiv Iₚ Iₚ s u v) =
    mfderiv Iₐ Iᵣ A (S u) (mfderiv Iₚ Iₐ S u v) at hD
  rw [mfderiv_eq_fderiv] at hD
  exact hD.trans ((hirzResidualAmbient_hamiltonian a b (S u) (mfderiv Iₚ Iₐ S u v)).trans
    (hirzResidualHamilton_pairing_pivot n a b i j u v).symm)

/-- A true native IsMomentMap witness for the effective residual
torus on the installed intrinsic symplectic quotient. -/
theorem hirzResidual_isMomentMap (n : ℕ) :
    IsMomentMap (hirzResidualNativeAction n) (hirzIntrinsicReducedSymplectic n)
      (hirzResidualMoment n) where
  smooth := hirzResidualMoment_contMDiff n
  hamiltonian := by
    intro X q v
    obtain ⟨⟨a,b⟩,rfl⟩ := hirzTorusAngleEquiv.surjective X
    obtain ⟨⟨i,j⟩,hq⟩ := hirzPivotCharts_cover n q
    let e := hirzPivotChart n i j
    let s := hirzPivotClass n i j
    let u := e q
    let w := mfderiv Iₚ Iₚ e q v
    have h₁ : s u = q := by
      have h := e.left_inv hq
      change (hirzPivotChart n i j).symm u = _ at h
      rw [hirzPivotChart_symm] at h
      exact h
    have h₂ : mfderiv Iₚ Iₚ s u w = v :=
      congrArg (fun L : V →L[ℝ] V ↦ L v) (hirzPivotDerivative_right n i j q hq)
    have h := hirzResidual_hamiltonian_on_pivot n a b i j u w
    change mfderiv Iₚ Iᵣ (fun x ↦ hirzResidualMoment n x (hirzTorusAngleEquiv (a,b)))
      (s u) (mfderiv Iₚ Iₚ s u w) =
      Form.eval₂ (hirzIntrinsicReducedForm n) (s u)
        ((hirzResidualNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) (s u))
        (mfderiv Iₚ Iₚ s u w) at h
    rw [h₂,h₁] at h
    exact h
  equivariant := by
    intro g q X
    rw [hirzTorus_adjoint_trivial]
    change hirzResidualMoment n (hirzResidualAction n g q) X = hirzResidualMoment n q X
    rw [hirzResidualMoment_invariant]

theorem hirzResidual_isHamiltonian (n : ℕ) :
    (hirzResidualNativeAction n).IsHamiltonian (hirzIntrinsicReducedSymplectic n) :=
  ⟨hirzResidualNativeAction_symplectic n,hirzResidualMoment n,hirzResidual_isMomentMap n⟩

/-- Undo the native Hamiltonian sign/scale for the exact printed
positive-coordinate convention. -/
def hirzResidualPrintedCoords (ξ : HirzLieDual) : ℝ × ℝ :=
  (-2:ℝ) • (ξ (hirzTorusAngleEquiv (1,0)), ξ (hirzTorusAngleEquiv (0,1)))

theorem hirzResidualPrintedCoords_eq (n : ℕ) (q : HirzQuotient n) :
    hirzResidualPrintedCoords (hirzResidualMoment n q) = hirzQuotientMoment n q := by
  let z := hirzQuotientMoment n q
  unfold hirzResidualPrintedCoords hirzResidualMoment
  rw [hirzLieCovector_angle,hirzLieCovector_angle]
  apply Prod.ext
  · change (-2:ℝ)*(((-1/2:ℝ)*z.1)*1+((-1/2:ℝ)*z.2)*0) = z.1
    ring
  · change (-2:ℝ)*(((-1/2:ℝ)*z.1)*0+((-1/2:ℝ)*z.2)*1) = z.2
    ring

theorem hirzResidualPrintedCoords_range (n : ℕ) :
    range (hirzResidualPrintedCoords ∘ hirzResidualMoment n) = convexHull ℝ (hirzVertices n) := by
  rw [show hirzResidualPrintedCoords ∘ hirzResidualMoment n = hirzQuotientMoment n from
    funext (hirzResidualPrintedCoords_eq n)]
  exact hirzQuotientMoment_range_printed n

end CannasHarness.Delzant.Ch29Hirzebruch
