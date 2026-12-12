import CannasHarness.Chapter11HoferNativeOpenHalfStripStokes
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The exact longitudinal Poisson equation on the positive half
plane, in the original real (s,t) chart. Both sides are built from
the literal native derivatives rather than auxiliary fields. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

/-- Native first partial in a fixed real direction. -/
def nativeCylinderPartial (a : P→ℝ) (v : P) (z : P) : ℝ :=
  fderiv ℝ a z v

/-- The ordinary Euclidean coordinate Laplacian in the true ordered
(s,t) plane chart, regardless of the product norm in the model. -/
def nativeCylinderLaplacian (a : P→ℝ) (z : P) : ℝ :=
  nativeCylinderPartial (nativeCylinderPartial a domainS) domainS z +
  nativeCylinderPartial (nativeCylinderPartial a domainT) domainT z

theorem nativeCylinderPartial_smoothOn_halfPlane (a : P→ℝ)
    (ha : ContDiffOn ℝ ∞ a hoferOpenHalfPlane) (v : P) :
    ContDiffOn ℝ ∞ (nativeCylinderPartial a v) hoferOpenHalfPlane := by
  have hd := ha.fderiv_of_isOpen hoferOpenHalfPlane_isOpen
    (show (∞ : ℕ∞ω)+1≤∞ by simp)
  exact hd.clm_apply contDiffOn_const

/-- The exact coordinate exterior differential only needs local
differentiability of the real-plane coefficient map at the point. -/
theorem actual_plane_exterior_pair_eq_partial_difference_at
    (B : PlaneOneCoefficients) (z : P) (hB : DifferentiableAt ℝ B z) :
    Form.eval₂ (Form.exteriorDerivative B) z domainS domainT =
      nativeCylinderPartial (nativePlaneCoefficient B domainT) domainS z -
        nativeCylinderPartial (nativePlaneCoefficient B domainS) domainT z := by
  have hT :
      nativeCylinderPartial (nativePlaneCoefficient B domainT) domainS z =
        (fderiv ℝ B z domainS) ![domainT] :=
    fderiv_continuousAlternatingMap_apply_const_apply hB ![domainT] domainS
  have hS :
      nativeCylinderPartial (nativePlaneCoefficient B domainS) domainT z =
        (fderiv ℝ B z domainT) ![domainS] :=
    fderiv_continuousAlternatingMap_apply_const_apply hB ![domainS] domainT
  rw [hT,hS]
  let ev : (P [⋀^Fin 2]→L[ℝ]ℝ)→ℝ := fun D=>D ![domainS,domainT]
  have h := congrArg ev (exteriorDerivative_model (E:=P) B z)
  change Form.eval₂ (Form.exteriorDerivative B) z domainS domainT=
      extDeriv B z ![domainS,domainT] at h
  rw [h,extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have hs : Fin.removeNth (0:Fin 2) (![domainS,domainT] : Fin 2→P)=![domainT] := by
    funext i; fin_cases i; rfl
  have ht : Fin.removeNth (1:Fin 2) (![domainS,domainT] : Fin 2→P)=![domainS] := by
    funext i; fin_cases i; rfl
  rw [hs,ht]
  change (1 : ℤ) • ((fderiv ℝ B z domainS) ![domainT]) +
    (-1 : ℤ) • ((fderiv ℝ B z domainT) ![domainS]) = _
  simp [sub_eq_add_neg]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Both longitudinal equations give true germs of the coefficients
of u*α. Differentiating these local equalities is what yields the
genuine second derivative of the symplectization coordinate. -/
theorem actual_hofer_longitudinal_poisson_eq_horizontal_density
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (z : P) (hz : z∈hoferOpenHalfPlane) :
    nativeCylinderLaplacian F.a z=nativeHalfHorizontalDensity α R J F.u z := by
  let B : PlaneOneCoefficients := actualCutoffPullback α F.u F.a unitHoferCutoff.toFun
  have hB : DifferentiableAt ℝ B z := by
    have hh := actual_local_pullback_contDiffAt α hα F.u hoferOpenHalfPlane_isOpen F.smooth_u z hz
    have he : B=(show PlaneOneCoefficients from Form.pullback (E:=P) F.u α) := by
      funext w
      simp [B,actualCutoffPullback,unitHoferCutoff]
    rw [he]
    exact hh.differentiableAt (by simp)
  have hT : nativePlaneCoefficient B domainT=ᶠ[𝓝 z] nativeCylinderPartial F.a domainS := by
    refine mem_of_superset (hoferOpenHalfPlane_isOpen.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainT w=fderiv ℝ F.a w domainS
    rw [actual_cutoff_plane_coefficient_eval]
    change 1 * Form.eval₁ α (F.u w) (mfderiv IP IE F.u w domainT)=_
    rw [one_mul]
    exact (F.equations w hw).real_s.symm
  have hS : nativePlaneCoefficient B domainS=ᶠ[𝓝 z] -nativeCylinderPartial F.a domainT := by
    refine mem_of_superset (hoferOpenHalfPlane_isOpen.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainS w = -(fderiv ℝ F.a w domainT)
    rw [actual_cutoff_plane_coefficient_eval]
    change 1 * Form.eval₁ α (F.u w) (mfderiv IP IE F.u w domainS)=_
    rw [one_mul,(F.equations w hw).real_t,neg_neg]
  have he := actual_plane_exterior_pair_eq_partial_difference_at B z hB
  have hh := actual_halfStrip_horizontal_eq_unit_cutoff α hα R hR J F z hz
  change nativeHalfHorizontalDensity α R J F.u z =
    Form.eval₂ (Form.exteriorDerivative B) z domainS domainT at hh
  rw [hh,he]
  unfold nativeCylinderLaplacian nativeCylinderPartial
  rw [hT.fderiv_eq,hS.fderiv_eq,fderiv_neg,neg_apply]
  exact (sub_neg_eq_add _ _).symm

/-- Nonnegative true Euclidean Laplacian from native horizontal
tameness, not from a given subharmonicity premise. -/
theorem actual_hofer_longitudinal_laplacian_nonnegative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (z : P) (hz : z∈hoferOpenHalfPlane) :
    0≤nativeCylinderLaplacian F.a z := by
  rw [actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz]
  exact (actual_halfStrip_horizontal_and_cutoff_nonnegative α hα R hR J F hJ
    unitHoferCutoff z hz).1

#print axioms nativeCylinderPartial_smoothOn_halfPlane
#print axioms actual_plane_exterior_pair_eq_partial_difference_at
#print axioms actual_hofer_longitudinal_poisson_eq_horizontal_density
#print axioms actual_hofer_longitudinal_laplacian_nonnegative
end CannasHarness.Smooth.Ch11HoferEnergy
