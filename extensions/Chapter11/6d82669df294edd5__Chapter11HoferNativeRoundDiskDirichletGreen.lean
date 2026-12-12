import CannasHarness.Chapter11HoferNativeBishopOriginalDiskPoisson

/-! The exact smooth-test Dirichlet–Green identity, derived from
the existing native round-disk Stokes theorem. No pole on the
closed disk is passed through Stokes. The singular boundary-normal
representation is a different statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn
local notation "l" => nativeCylinderPartial
local notation "lap" => nativeCylinderLaplacian

private def nativeHoferGreenS (a w : P→ℝ) (b : ℝ) (x : P) : ℝ :=
  (a x-b)*l w domainT x-w x*l a domainT x
private def nativeHoferGreenT (a w : P→ℝ) (b : ℝ) (x : P) : ℝ :=
  w x*l a domainS x-(a x-b)*l w domainS x

private def nativeHoferOneAlternatingCoordinates :
    (P→L[ℝ]ℝ) ≃L[ℝ] (P [⋀^Fin 1]→L[ℝ]ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=P) (F:=ℝ)
    (0:Fin 1)).toContinuousLinearEquiv

def nativeHoferDirichletGreenForm (a w : P→ℝ) (b : ℝ) : PlaneOneCoefficients :=
  fun x=>nativeHoferOneAlternatingCoordinates
    ((nativeHoferGreenS a w b x) • (ContinuousLinearMap.fst ℝ ℝ ℝ)+
      (nativeHoferGreenT a w b x) • (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem native_hofer_dirichlet_green_form_eval (a w : P→ℝ) (b : ℝ) (x v : P) :
    nativePlaneCoefficient (nativeHoferDirichletGreenForm a w b) v x =
      nativeHoferGreenS a w b x*v.1+nativeHoferGreenT a w b x*v.2 := rfl

private theorem native_hofer_real_partial_smoothOn {U : Set P} (hU : IsOpen U)
    {a : P→ℝ} (ha : ContDiffOn ℝ ∞ a U) (v : P) :
    ContDiffOn ℝ ∞ (l a v) U :=
  (ha.fderiv_of_isOpen hU (show (∞:ℕ∞ω)+1≤∞ by simp)).clm_apply contDiffOn_const

theorem native_hofer_dirichlet_green_form_smoothOn
    (a w : P→ℝ) (b : ℝ) {U : Set P} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (nativeHoferDirichletGreenForm a w b) U := by
  have hS : ContDiffOn ℝ ∞ (nativeHoferGreenS a w b) U :=
    ((ha.sub contDiffOn_const).mul (native_hofer_real_partial_smoothOn hU hw domainT)).sub
      (hw.mul (native_hofer_real_partial_smoothOn hU ha domainT))
  have hT : ContDiffOn ℝ ∞ (nativeHoferGreenT a w b) U :=
    (hw.mul (native_hofer_real_partial_smoothOn hU ha domainS)).sub
      ((ha.sub contDiffOn_const).mul (native_hofer_real_partial_smoothOn hU hw domainS))
  exact nativeHoferOneAlternatingCoordinates.contDiff.comp_contDiffOn
    ((hS.smul contDiffOn_const).add (hT.smul contDiffOn_const))

theorem native_hofer_dirichlet_green_exterior
    (a w : P→ℝ) (b : ℝ) {U : Set P} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hw : ContDiffOn ℝ ∞ w U) (x : P) (hx : x∈U) :
    nativeHoferPlaneExteriorDensity (nativeHoferDirichletGreenForm a w b) x =
      w x*lap a x-(a x-b)*lap w x := by
  let β := nativeHoferDirichletGreenForm a w b
  have hN := hU.mem_nhds hx
  have hBs := native_hofer_dirichlet_green_form_smoothOn a w b hU ha hw
  have hB := ((hBs x hx).contDiffAt hN).differentiableAt (by simp)
  have hA := ((ha x hx).contDiffAt hN).differentiableAt (by simp)
  have hW := ((hw x hx).contDiffAt hN).differentiableAt (by simp)
  have hAb : DifferentiableAt ℝ (fun q=>a q-b) x := hA.sub_const b
  have hAp (v : P) : DifferentiableAt ℝ (l a v) x :=
    (((native_hofer_real_partial_smoothOn hU ha v) x hx).contDiffAt hN).differentiableAt (by simp)
  have hWp (v : P) : DifferentiableAt ℝ (l w v) x :=
    (((native_hofer_real_partial_smoothOn hU hw v) x hx).contDiffAt hN).differentiableAt (by simp)
  have hS : nativePlaneCoefficient β domainS=nativeHoferGreenS a w b := by
    funext q
    simp [β,native_hofer_dirichlet_green_form_eval,domainS]
  have hT : nativePlaneCoefficient β domainT=nativeHoferGreenT a w b := by
    funext q
    simp [β,native_hofer_dirichlet_green_form_eval,domainT]
  change Form.eval₂ (Form.exteriorDerivative β) x domainS domainT=_
  rw [actual_plane_exterior_pair_eq_partial_difference_at β x hB,hS,hT]
  unfold nativeHoferGreenS nativeHoferGreenT
  have hWa (v : P) : DifferentiableAt ℝ (fun q=>w q*l a v q) x := hW.mul (hAp v)
  have hAw (v : P) : DifferentiableAt ℝ (fun q=>(a q-b)*l w v q) x := hAb.mul (hWp v)
  change fderiv ℝ (fun q=>w q*l a domainS q-(a q-b)*l w domainS q) x domainS-
    fderiv ℝ (fun q=>(a q-b)*l w domainT q-w q*l a domainT q) x domainT=_
  rw [fderiv_fun_sub (hWa domainS) (hAw domainS),
    fderiv_fun_sub (hAw domainT) (hWa domainT)]
  rw [fderiv_fun_mul hW (hAp domainS),fderiv_fun_mul hAb (hWp domainS),
    fderiv_fun_mul hAb (hWp domainT),fderiv_fun_mul hW (hAp domainT)]
  simp only [fderiv_sub_const,sub_apply,add_apply,
    smul_apply,smul_eq_mul]
  unfold nativeCylinderLaplacian nativeCylinderPartial
  ring

theorem actual_native_round_disk_dirichlet_green_for_smooth_test
    (a w : P→ℝ) (b : ℝ) {U : Set P} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hw : ContDiffOn ℝ ∞ w U)
    {r : ℝ} (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hTrace : ∀ x∈nativeRoundBoundary r,a x=b) :
    IntegrableOn (fun x=>w x*lap a x-(a x-b)*lap w x) (nativeHoferRoundDisk r) volume ∧
    (∫ x in nativeHoferRoundDisk r,(w x*lap a x-(a x-b)*lap w x) ∂volume)=
     (k*r)*(∫ t in (0:ℝ)..1,w (nativeHoferCircle r t)*
       nativeHoferOriginalOutwardHeightJet r a (nativeHoferCircle r t)) := by
  let β := nativeHoferDirichletGreenForm a w b
  have hΒ : ContDiffOn ℝ ∞ β U := native_hofer_dirichlet_green_form_smoothOn a w b hU ha hw
  obtain ⟨hInt,hSt⟩ := actual_native_local_round_disk_stokes β hU hΒ r hr hD
  have hEq : EqOn (nativeHoferPlaneExteriorDensity β) (fun x=>w x*lap a x-(a x-b)*lap w x)
      (nativeHoferRoundDisk r) :=
    fun x hx=>native_hofer_dirichlet_green_exterior a w b hU ha hw x
      (hD (native_hofer_round_disk_subset_closed r hx))
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  refine ⟨hInt.congr_fun hEq hm,?_⟩
  rw [←setIntegral_congr_fun hm hEq,hSt,nativeHoferCircleOneFormIntegral,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  let x := nativeHoferCircle r t
  have hx : x∈nativeRoundBoundary r := native_hofer_circle_radius_sq r t
  have hX : a x=b := hTrace x hx
  change nativePlaneCoefficient (nativeHoferDirichletGreenForm a w b) (nativeHoferCircleVelocity r t) x=
    (k*r)*(w x*nativeHoferOriginalOutwardHeightJet r a x)
  rw [native_hofer_dirichlet_green_form_eval]
  change nativeHoferGreenS a w b x*(-(k*x.2))+nativeHoferGreenT a w b x*(k*x.1)=_
  unfold nativeHoferGreenS nativeHoferGreenT
  rw [hX,sub_self]
  let A := fderiv ℝ a x
  have hV : x.1 • domainS+x.2 • domainT=x := by ext <;> simp [domainS,domainT]
  have he : nativeHoferOriginalOutwardHeightJet r a x=r⁻¹*(x.1*A domainS+x.2*A domainT) := by
    change A (r⁻¹ • x)=_
    rw [map_smul,smul_eq_mul]
    have he' := congrArg A hV
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he'
    rw [he']
  change (0*l w domainT x-w x*A domainT)*(-(k*x.2))+
    (w x*A domainS-0*l w domainS x)*(k*x.1)=
      (k*r)*(w x*nativeHoferOriginalOutwardHeightJet r a x)
  rw [he]
  field_simp [hr.ne']
  ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_round_disk_dirichlet_green_for_smooth_harmonic_test
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X) (n : ℕ)
    (w : P→ℝ) {V : Set P} (hV : IsOpen V) (hDV : nativeHoferRoundClosedDisk r⊆V)
    (hw : ContDiffOn ℝ ∞ w V)
    (hH : ∀ x∈nativeHoferRoundDisk r,lap w x=0) :
    let f := nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n)
    IntegrableOn (fun x=>w x*f x) (nativeHoferRoundDisk r) volume ∧
    (∫ x in nativeHoferRoundDisk r,w x*f x ∂volume)=
      (k*r)*(∫ t in (0:ℝ)..1,w (nativeHoferCircle r t)*
        nativeHoferOriginalOutwardHeightJet r (F.height n) (nativeHoferCircle r t)) := by
  let f := nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n)
  obtain ⟨hInt,hGreen⟩ := actual_native_round_disk_dirichlet_green_for_smooth_test
    (F.height n) w (F.boundaryHeight n) ((F.isOpen_neighborhood n).inter hV)
    ((F.height_smooth n).mono inter_subset_left) (hw.mono inter_subset_right)
    hr (subset_inter (F.roundClosed_subset n) hDV) (F.disk_constant_height n)
  have hEq : EqOn (fun x=>w x*lap (F.height n) x-(F.height n x-F.boundaryHeight n)*lap w x)
      (fun x=>w x*f x) (nativeHoferRoundDisk r) := by
    intro x hx
    change w x*lap (F.height n) x-(F.height n x-F.boundaryHeight n)*lap w x=w x*f x
    rw [hH x hx,mul_zero,sub_zero,
      actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n x hx]
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  exact ⟨hInt.congr_fun hEq hm,(setIntegral_congr_fun hm hEq).symm.trans hGreen⟩

#print axioms native_hofer_dirichlet_green_form_smoothOn
#print axioms native_hofer_dirichlet_green_exterior
#print axioms actual_native_round_disk_dirichlet_green_for_smooth_test
#print axioms actual_native_bishop_round_disk_dirichlet_green_for_smooth_harmonic_test
end CannasHarness.Smooth.Ch11HoferNativeBoundary
