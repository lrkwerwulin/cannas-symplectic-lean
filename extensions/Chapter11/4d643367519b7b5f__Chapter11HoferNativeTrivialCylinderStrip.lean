import CannasHarness.Chapter11HoferNativePeriodicStripFlux
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! Actual trivial cylinder over a given normalized Reeb orbit,
not an existence argument for an orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open scoped ContDiff Manifold
open Set Function MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch27NativeCompactFlow Ch30ActualCircleCoupling
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def trivialCylinderHeight (T : ℝ) : P→L[ℝ]ℝ :=
  T • ContinuousLinearMap.fst ℝ ℝ ℝ
def trivialCylinderTime (T : ℝ) : P→L[ℝ]ℝ :=
  T • ContinuousLinearMap.snd ℝ ℝ ℝ
def trivialCylinderMap (γ : ℝ→M) (T : ℝ) : P→M :=
  γ∘trivialCylinderTime T

theorem trivialCylinderHeight_apply (T s t : ℝ) : trivialCylinderHeight T (s,t)=T*s := rfl
theorem trivialCylinderTime_apply (T s t : ℝ) : trivialCylinderTime T (s,t)=T*t := rfl

/-- The actual smoothness of any given complete native trajectory
follows from uniqueness and the constructed smooth compact flow. -/
theorem actual_compact_native_trajectory_contMDiff [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] (R : SmoothVectorField E M) (γ : ℝ→M)
    (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint) : ContMDiff IR IE ∞ γ := by
  have hK : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure
      (subset_univ _)
  obtain ⟨F,hF⟩ := actual_native_smooth_compactly_supported_complete_flow R hK
  have hLine : ContMDiff IR (ModelWithCorners.prod IE IR) ∞ (fun t : ℝ=>(γ 0,t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hSmooth := hF.comp hLine
  have hEq : (fun t=>F.eval (γ 0,t))=γ :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0)
      (native_field_contMDiff_one R) (F.derivative (γ 0)) hγ (F.zero (γ 0))
  rw [← hEq]
  exact hSmooth

/-- True derivatives of the native trivial cylinder in the two
oriented coordinate directions. -/
theorem actual_trivialCylinder_map_derivatives
    (R : SmoothVectorField E M) (γ : ℝ→M)
    (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint) (T : ℝ) (z : P) :
    (show P→L[ℝ]E from mfderiv IP IE (trivialCylinderMap γ T) z) domainS=0 ∧
    (show P→L[ℝ]E from mfderiv IP IE (trivialCylinderMap γ T) z) domainT =
      T • (show E from R.atPoint (trivialCylinderMap γ T z)) := by
  let A := trivialCylinderTime T
  let L : ℝ→L[ℝ]ℝ := 1
  let V : E := R.atPoint (γ (A z))
  let Dγ : ℝ→L[ℝ]E := mfderiv IR IE γ (A z)
  let D : P→L[ℝ]E := mfderiv IP IE (trivialCylinderMap γ T) z
  let DA : P→L[ℝ]ℝ := mfderiv IP IR A z
  have hDγ : Dγ=L.smulRight V := (hγ (A z)).mfderiv
  have hDA : DA=A := A.hasFDerivAt.hasMFDerivAt.mfderiv
  have hD₀ : D=Dγ.comp DA :=
    mfderiv_comp z (hγ (A z)).mdifferentiableAt A.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hD : D=(L.smulRight V).comp A := by rw [hD₀,hDA,hDγ]
  have hs : A domainS=0 := by change T*0=0; simp
  have ht : A domainT=T := by change T*1=T; simp
  change D domainS=0 ∧ D domainT=T•V
  constructor
  · rw [hD,ContinuousLinearMap.comp_apply,hs,map_zero]
  · rw [hD,ContinuousLinearMap.comp_apply,ht,ContinuousLinearMap.smulRight_apply,
      show L T=T from rfl]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem native_eval_one_apply_smul
    (α : Form E M 1) (p : M) (c : ℝ) (v : E) :
    Form.eval₁ α p (c•v)=c*Form.eval₁ α p v := by
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  let A : E→L[ℝ]ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0:Fin 1)).symm B
  have h (w : E) : A w=B ![w] := by
    change B (fun _=>w)=B ![w]
    congr 1
    funext i
    fin_cases i
    rfl
  change B ![c•v]=c*B ![v]
  rw [← h (c•v),map_smul,smul_eq_mul,h v]

private theorem actual_trivialCylinder_horizontal_vertical_values
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint) (T : ℝ) (z : P) :
    Form.eval₁ α (trivialCylinderMap γ T z)
      (mfderiv IP IE (trivialCylinderMap γ T) z domainS)=0 ∧
    Form.eval₁ α (trivialCylinderMap γ T z)
      (mfderiv IP IE (trivialCylinderMap γ T) z domainT)=T := by
  let p := trivialCylinderMap γ T z
  let D : P→L[ℝ]E := mfderiv IP IE (trivialCylinderMap γ T) z
  let V : E := R.atPoint p
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  have hD : D domainS=0 ∧ D domainT=T•V := actual_trivialCylinder_map_derivatives R γ hγ T z
  change B ![D domainS]=0 ∧ B ![D domainT]=T
  constructor
  · rw [hD.1]
    exact B.map_coord_zero 0 rfl
  · rw [hD.2]
    change Form.eval₁ α p (T•V)=T
    rw [native_eval_one_apply_smul, (hR p).1,mul_one]

/-- The actual end flux is the period times the cutoff at the
real cylinder height. -/
theorem actual_hofer_trivialCylinder_end_flux
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint) (T : ℝ) (φ : ℝ→ℝ) (s : ℝ) :
    nativeCutoffEndFlux α (trivialCylinderMap γ T) (trivialCylinderHeight T) φ s =
      T*φ (T*s) := by
  have hCoeff (t : ℝ) :
      nativePlaneCoefficient (actualCutoffPullback α (trivialCylinderMap γ T)
        (trivialCylinderHeight T) φ) domainT (s,t) = φ (T*s)*T := by
    rw [actual_cutoff_plane_coefficient_eval,trivialCylinderHeight_apply,
      (actual_trivialCylinder_horizontal_vertical_values α R hR γ hγ T (s,t)).2]
  unfold nativeCutoffEndFlux
  simp_rw [hCoeff]
  rw [intervalIntegral.integral_const]
  simp [mul_comm]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Native normalized cylinder's actual finite-strip integral is a
cutoff difference times its given positive period. -/
theorem actual_hofer_trivialCylinder_cutoff_strip_integral
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint)
    (T : ℝ) (hPer : Function.Periodic γ T) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (s₀ s₁ : ℝ) (hs : s₀≤s₁) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1), actualHoferDensity α (trivialCylinderMap γ T)
      (trivialCylinderHeight T) φ z ∂(volume.prod volume)) =
      T*(φ (T*s₁)-φ (T*s₀)) := by
  have hu : ContMDiff IP IE ∞ (trivialCylinderMap γ T) :=
    (actual_compact_native_trajectory_contMDiff R γ hγ).comp (trivialCylinderTime T).contDiff.contMDiff
  have hsU (s : ℝ) : trivialCylinderMap γ T (s,1)=trivialCylinderMap γ T (s,0) := by
    change γ (trivialCylinderTime T (s,1))=γ (trivialCylinderTime T (s,0))
    rw [trivialCylinderTime_apply,trivialCylinderTime_apply,mul_one,mul_zero]
    simpa only [zero_add] using hPer 0
  have hsA (s : ℝ) : trivialCylinderHeight T (s,1)=trivialCylinderHeight T (s,0) := rfl
  rw [actual_hofer_cutoff_strip_boundary_flux α hα _ hu _ (trivialCylinderHeight T).contDiff
    φ hφ hsU hsA s₀ s₁ hs,actual_hofer_trivialCylinder_end_flux α R hR γ hγ,
    actual_hofer_trivialCylinder_end_flux α R hR γ hγ]
  ring

/-- Pointwise literal density of the given trivial cylinder. -/
theorem actual_hofer_trivialCylinder_density
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint)
    (T : ℝ) (φ : ℝ→ℝ) (hφ : Differentiable ℝ φ) (z : P) :
    actualHoferDensity α (trivialCylinderMap γ T) (trivialCylinderHeight T) φ z =
      deriv φ (T*z.1)*T^2 := by
  let a := trivialCylinderHeight T
  let u := trivialCylinderMap γ T
  have hu : ContMDiff IP IE ∞ u :=
    (actual_compact_native_trajectory_contMDiff R γ hγ).comp (trivialCylinderTime T).contDiff.contMDiff
  have ha : fderiv ℝ a z=a := a.hasFDerivAt.fderiv
  have hS : a domainS=T := by change T*1=T; simp
  have hT : a domainT=0 := by change T*0=0; simp
  have hD := actual_trivialCylinder_map_derivatives R γ hγ T z
  have hv := actual_trivialCylinder_horizontal_vertical_values α R hR γ hγ T z
  have hd : Form.eval₂ (Form.exteriorDerivative α) (u z)
      (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)=0 := by
    let D : P→L[ℝ]E := mfderiv IP IE u z
    let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u z)
    have hDz : D domainS=0 := hD.1
    change B ![D domainS,D domainT]=0
    rw [hDz]
    exact B.map_coord_zero 0 rfl
  unfold actualHoferDensity
  rw [actual_cutoff_pullback_exterior_pair α hα u isOpen_univ hu.contMDiffOn a φ
    z (mem_univ z) a.differentiableAt (hφ (a z)),ha,hS,hT,hv.1,hv.2,hd]
  change deriv φ (T*z.1)*(T*T-0*0)+φ (T*z.1)*0 = _
  ring

#print axioms actual_compact_native_trajectory_contMDiff
#print axioms actual_trivialCylinder_map_derivatives
#print axioms actual_hofer_trivialCylinder_end_flux
#print axioms actual_hofer_trivialCylinder_cutoff_strip_integral
#print axioms actual_hofer_trivialCylinder_density
end CannasHarness.Smooth.Ch11HoferEnergy
