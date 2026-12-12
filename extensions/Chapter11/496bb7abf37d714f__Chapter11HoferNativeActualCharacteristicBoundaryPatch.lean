import CannasHarness.Chapter11HoferNativeCharacteristicTotallyRealLinear

/-! The genuine tangent image of the fixed-height immersion into the
symplectization is totally real precisely on the open regular
characteristic patch. The proof uses the native product mfderiv. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHeightDiskLift (ι : P→M) (height : ℝ) : P→ℝ×M :=
  fun p=>(height,ι p)

def nativeHeightDiskTangent (ι : P→M) (height : ℝ) (p : P) : Submodule ℝ (ℝ×E) :=
  (mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p).toLinearMap.range

omit [IsManifold IE ∞ M] in
theorem native_height_disk_lift_actual_derivative (ι : P→M) (height : ℝ) (p v : P)
    (hι : MDifferentiableAt IP IE ι p) :
    mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p v=
      (0,mfderiv IP IE ι p v) := by
  have h := native_symplectization_product_actual_derivative ι
    (fun _=>height) p v hι (differentiableAt_const height)
  have h0 : fderiv ℝ (fun _ : P=>height) p v=0 := by simp
  rw [h0] at h
  exact h

def nativeCharacteristicDiskDerivative (ι : P→M) (p : P) : P→L[ℝ]E :=
  mfderiv IP IE ι p

omit [IsManifold IE ∞ M] in
theorem native_height_disk_tangent_is_zero_height (ι : P→M) (height : ℝ) (p : P)
    (hι : MDifferentiableAt IP IE ι p) :
    nativeHeightDiskTangent (E:=E) ι height p=
      nativeZeroHeightPlane (nativeCharacteristicDiskDerivative (E:=E) ι p).toLinearMap.range := by
  ext v
  rw [native_zero_height_plane_mem]
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hv
    change mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p w=v at hw
    rw [native_height_disk_lift_actual_derivative ι height p w hι] at hw
    exact ⟨(congrArg Prod.fst hw).symm,LinearMap.mem_range.mpr ⟨w,congrArg Prod.snd hw⟩⟩
  · rintro ⟨h0,hW⟩
    obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hW
    apply LinearMap.mem_range.mpr
    refine ⟨w,?_⟩
    change mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p w=v
    rw [native_height_disk_lift_actual_derivative ι height p w hι]
    exact Prod.ext h0.symm hw

def nativeCharacteristicRegularPatch (α : Form E M 1) (ι : P→M) (U : Set P) : Set P :=
  {p∈U | ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0}

theorem native_characteristic_tangent_regularity_isOpen (α : Form E M 1) (hα : α.IsSmooth)
    (ι : P→M) {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) :
    IsOpen (nativeCharacteristicRegularPatch α ι U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hpU,v,hv⟩ := hp
  let c (x : P) : ℝ := Form.eval₁ α (ι x) (mfderiv IP IE ι x v)
  have hEval : Continuous (fun A : P [⋀^Fin 1]→L[ℝ]ℝ=>A ![v]) :=
    continuous_eval_const (![v] : Fin 1→P)
  have hf : c=(fun x : P=>(Form.pullback (E:=P) ι α x) ![v]) := by
    funext x
    change (α (ι x)) ![mfderiv IP IE ι x v] =
      (α (ι x)) (fun i=>mfderiv IP IE ι x (![v] i))
    congr 1
    funext i
    fin_cases i
    rfl
  have hc : ContinuousAt c p := by
    rw [hf]
    exact hEval.continuousAt.comp (actual_local_pullback_contDiffAt α hα ι hU hι p hpU).continuousAt
  have h0 : ({0}ᶜ : Set ℝ)∈𝓝 (c p) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa only [c,mem_compl_iff,mem_singleton_iff] using hv)
  filter_upwards [hU.mem_nhds hpU,hc.preimage_mem_nhds h0] with w hw hwc
  change c w∈({0}ᶜ : Set ℝ) at hwc
  exact ⟨hw,v,by simpa only [c,mem_compl_iff,mem_singleton_iff] using hwc⟩

variable [FiniteDimensional ℝ E]

theorem actual_native_characteristic_disk_slice_totally_real_iff
    (he : Module.finrank ℝ E=3) (α : Form E M 1)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (ι : P→M) (height : ℝ) (p : P)
    (hι : MDifferentiableAt IP IE ι p) (hInj : Injective (mfderiv IP IE ι p)) :
    let L := nativeHeightDiskTangent (E:=E) ι height p
    let C := nativeCylindricalJAt α R J (ι p)
    IsCompl L (L.map C.toLinearMap) ↔
      ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0 := by
  let q := ι p
  let A := nativeHoferContactCovector α q
  let r : E := R.atPoint q
  let W := (nativeCharacteristicDiskDerivative (E:=E) ι p).toLinearMap.range
  let L := nativeZeroHeightPlane W
  let C := nativeCylindricalJ A r (J q)
  have hW : Module.finrank ℝ W=2 := calc
    _=Module.finrank ℝ P := LinearMap.finrank_range_of_inj hInj
    _=2 := by simp [CylinderModel,Module.finrank_prod]
  have hA : A r=1 := (native_hofer_contact_covector_apply α q r).trans (hR q).1
  have hAJ (w : E) : A w=0→A (J q w)=0 := by
    simpa only [A,native_hofer_contact_covector_apply] using hJ q w
  have hAJ₂ (w : E) : A w=0→J q (J q w)=-w := by
    simpa only [A,native_hofer_contact_covector_apply] using hJ₂ q w
  change IsCompl (nativeHeightDiskTangent (E:=E) ι height p)
    ((nativeHeightDiskTangent (E:=E) ι height p).map C.toLinearMap) ↔
    ∃ v : P,Form.eval₁ α q (mfderiv IP IE ι p v)≠0
  rw [native_height_disk_tangent_is_zero_height ι height p hι]
  change IsCompl L (L.map C.toLinearMap) ↔ ∃ v : P,Form.eval₁ α q (mfderiv IP IE ι p v)≠0
  rw [native_cylindrical_height_slice_compl_iff A r (J q) W he hW hA hAJ hAJ₂]
  have hCol (v : P) : A ((nativeCharacteristicDiskDerivative (E:=E) ι p).toLinearMap v) =
      Form.eval₁ α q (mfderiv IP IE ι p v) := by
    change nativeHoferContactCovector α q (mfderiv IP IE ι p v) = _
    rw [native_hofer_contact_covector_apply]
  constructor
  · rintro ⟨w,hw,hαw⟩
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hw
    exact ⟨v,fun hh=>hαw ((hCol v).trans hh)⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,LinearMap.mem_range.mpr ⟨v,rfl⟩,fun hh=>hv ((hCol v).symm.trans hh)⟩

theorem actual_native_characteristic_open_totally_real_patch
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (ι : P→M) {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hInj : ∀ p∈U,Injective (mfderiv IP IE ι p)) (height : ℝ) :
    IsOpen (nativeCharacteristicRegularPatch α ι U) ∧
    ∀ p∈U,
      let L := nativeHeightDiskTangent (E:=E) ι height p
      let C := nativeCylindricalJAt α R J (ι p)
      IsCompl L (L.map C.toLinearMap) ↔ p∈nativeCharacteristicRegularPatch α ι U := by
  refine ⟨native_characteristic_tangent_regularity_isOpen α hα ι hU hι,fun p hp=>?_⟩
  have hd := ((hι p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  exact (actual_native_characteristic_disk_slice_totally_real_iff he α R hR J hJ hJ₂ ι height p hd
    (hInj p hp)).trans ⟨fun h=>⟨hp,h⟩,fun h=>h.2⟩

#print axioms native_height_disk_lift_actual_derivative
#print axioms native_height_disk_tangent_is_zero_height
#print axioms native_characteristic_tangent_regularity_isOpen
#print axioms actual_native_characteristic_disk_slice_totally_real_iff
#print axioms actual_native_characteristic_open_totally_real_patch
end CannasHarness.Smooth.Ch11HoferNativeBoundary
