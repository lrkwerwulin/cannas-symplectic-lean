import CannasHarness.Chapter11HoferNativePlanarCompactMaximum

/-! The real height deficit for the actual given Bishop disks and
their genuine Cayley reparametrizations. The common seam height is
the original one shifted by the precise boundary constant. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch16LocalExteriorCalculus Ch27ActualPullback
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_round_height_le_boundary
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ) (z : P) (hz : z∈nativeHoferRoundClosedDisk r) :
    F.height n z≤F.boundaryHeight n := by
  let A := nativeHoferRoundClosedDisk r
  let U := nativeHoferRoundDisk r
  let a := F.height n
  let q := F.boundaryHeight n
  let f := fun y=>1*a y+0*a y+(-q)
  have hUA : U⊆A := native_hofer_round_disk_subset_closed r
  have hV := F.isOpen_neighborhood n
  have hS := F.height_smooth n
  have hCS : ContDiffOn ℝ ∞ f (F.neighborhood n) :=
    ((contDiffOn_const.mul hS).add (contDiffOn_const.mul hS)).add contDiffOn_const
  have hLap (y : P) (hy : y∈U) : 0≤nativeCylinderLaplacian f y := by
    rw [native_hofer_actual_laplacian_linear a a 1 0 (-q) hV hS hS y (F.roundClosed_subset n (hUA hy)),
      one_mul,zero_mul,add_zero,actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n y hy]
    exact (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ n).2 y hy
  have hB (y : P) (hy : y∈A) (hnot : y∉U) : f y≤0 := by
    have hy' : y∈nativeRoundBoundary r := le_antisymm hy (not_lt.mp hnot)
    simp [f,a,q,F.disk_constant_height n y hy']
  have H := native_hofer_compact_planar_weak_maximum f 0 (r^2) (sq_nonneg r)
    (native_hofer_round_closed_disk_isCompact hr.le) (native_hofer_round_disk_isOpen r) hUA
    (fun y hy=>by rw [sub_zero]; exact (show nativeHoferRadiusSq y≤r^2 from hy))
    (hCS.continuousOn.mono (F.roundClosed_subset n)) (hCS.mono (hUA.trans (F.roundClosed_subset n))) hLap hB z hz
  simpa only [f,one_mul,zero_mul,add_zero,←sub_eq_add_neg,sub_nonpos,a,q] using H

theorem native_hofer_true_open_cylindrical_CR_height_laplacian
    (α : Form E M 1) (hα : α.IsSmooth) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ w∈U,CylindricalCRAt α X (J (u w)) u a w) (z : P) (hz : z∈U) :
    nativeCylinderLaplacian a z=nativeHalfHorizontalDensity α X (fun p v=>J p v) u z := by
  let B : PlaneOneCoefficients := actualCutoffPullback α u a unitHoferCutoff.toFun
  have hB : DifferentiableAt ℝ B z := by
    have he : B=(show PlaneOneCoefficients from Form.pullback (E:=P) u α) := by
      funext w
      simp [B,actualCutoffPullback,unitHoferCutoff]
    rw [he]
    exact (actual_local_pullback_contDiffAt α hα u hU hu z hz).differentiableAt (by simp)
  have hT : nativePlaneCoefficient B domainT=ᶠ[𝓝 z] nativeCylinderPartial a domainS := by
    refine mem_of_superset (hU.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainT w=fderiv ℝ a w domainS
    rw [actual_cutoff_plane_coefficient_eval]
    change 1*Form.eval₁ α (u w) (mfderiv IP IE u w domainT)=_
    rw [one_mul]
    exact (hCR w hw).real_s.symm
  have hS : nativePlaneCoefficient B domainS=ᶠ[𝓝 z] -nativeCylinderPartial a domainT := by
    refine mem_of_superset (hU.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainS w= -(fderiv ℝ a w domainT)
    rw [actual_cutoff_plane_coefficient_eval]
    change 1*Form.eval₁ α (u w) (mfderiv IP IE u w domainS)=_
    rw [one_mul,(hCR w hw).real_t,neg_neg]
  have hAd := ((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hPair := actual_hofer_density_identity α hα X hX (J (u z)) u hU hu a (fun _=>1)
    z hz hAd (differentiableAt_const (c:=(1:ℝ))) (hCR z hz)
  have hE : nativeHalfHorizontalDensity α X (fun p v=>J p v) u z=
      Form.eval₂ (Form.exteriorDerivative B) z domainS domainT := by
    simpa [unitHoferCutoff,nativeHalfHorizontalDensity,B,actualHoferDensity] using hPair.symm
  rw [hE,actual_plane_exterior_pair_eq_partial_difference_at B z hB]
  unfold nativeCylinderLaplacian nativeCylinderPartial
  rw [hT.fderiv_eq,hS.fderiv_eq,fderiv_neg,neg_apply,sub_neg_eq_add]
  rfl

def nativeHoferBishopCayleyHeightDeficit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (n : ℕ) (z : P) : ℝ :=
  height-nativeHoferBishopCayleyFixedHeight F b ρ height n z

theorem actual_native_bishop_Cayley_height_deficit_geometry
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) :
    let a := nativeHoferBishopCayleyFixedHeight F b ρ height n
    let w := nativeHoferBishopCayleyHeightDeficit F b ρ height n
    ContinuousOn w nativeHoferCRClosedLeft ∧
    (∀ z∈nativeHoferCRClosedLeft,0≤w z) ∧ ContDiffOn ℝ ∞ w nativeHoferCROpenLeft ∧
    (∀ z∈nativeHoferCROpenLeft,nativeCylinderLaplacian w z≤0) ∧
    ∀ z : P,z.1=0→ w z=0 ∧ HasFDerivAt w (-(fderiv ℝ a z)) z := by
  let a := nativeHoferBishopCayleyFixedHeight F b ρ height n
  let u := nativeHoferBishopCayleyProjection F b ρ n
  let w := nativeHoferBishopCayleyHeightDeficit F b ρ height n
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  have hU := native_hofer_CR_open_left_isOpen
  have hs : nativeHoferCROpenLeft⊆nativeHoferCRClosedLeft :=
    fun z hz=>show z.1≤0 from (show z.1<0 from hz).le
  obtain ⟨huC,haC⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ n
  have hu : ContMDiffOn IP IE ∞ u nativeHoferCROpenLeft := huC.mono hs
  have ha : ContDiffOn ℝ ∞ a nativeHoferCROpenLeft := haC.mono hs
  have hw : ContDiffOn ℝ ∞ w nativeHoferCROpenLeft := contDiffOn_const.sub ha
  have hCR := actual_native_cayley_chart_interior_CR α X hX J hJ₂ (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) hr (hρ n)
    (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) (F.boundaryHeight n-height)
    (F.roundClosed_subset n) (F.disk_CR n)
  refine ⟨continuousOn_const.sub haC.continuousOn,?_,hw,?_,?_⟩
  · intro z hz
    have h := actual_native_bishop_original_round_height_le_boundary F hr hα hX hJ n (T z)
      (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz)
    change 0≤height-(F.height n (T z)-(F.boundaryHeight n-height))
    linarith
  · intro z hz
    have hEq := native_hofer_true_open_cylindrical_CR_height_laplacian α hα X hX J u a hU hu ha hCR z hz
    have hP : 0≤nativeCylinderLaplacian a z := hEq ▸ hJ _ _ (reebProjection_in_contact_plane α X hX _ _)
    have e : w=(fun z=>(-1:ℝ)*a z+0*a z+height) := by funext q; change height-a q=_; ring
    change nativeCylinderLaplacian w z≤0
    rw [e,native_hofer_actual_laplacian_linear a a (-1) 0 height hU ha ha z hz]
    linarith
  · intro z hz
    have hTz : T z∈F.neighborhood n := F.roundClosed_subset n
      (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz.le)
    have hTrace := actual_native_cayley_boundary_trace hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n))
      (F.projection n) ι (F.filling n) (F.height n) (F.boundaryHeight n)
      (F.boundaryHeight n-height) K (F.filling_image n) (F.disk_constant_height n) (F.boundary_filling n) z hz
    have hDiff := ((F.height_smooth n _ hTz).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hTz)).differentiableAt (by simp)
    have haD : DifferentiableAt ℝ a z :=
      ((hDiff.hasFDerivAt.comp z (native_cayley_left_hasFDerivAt hr (hρ n) _ z hz.le)).sub_const _).differentiableAt
    refine ⟨?_ ,?_⟩
    · change height-(F.height n (T z)-(F.boundaryHeight n-height))=0
      linarith [hTrace.2.1]
    · change HasFDerivAt (fun x=>height-a x) (-(fderiv ℝ a z)) z
      exact haD.hasFDerivAt.const_sub height

#print axioms actual_native_bishop_original_round_height_le_boundary
#print axioms native_hofer_true_open_cylindrical_CR_height_laplacian
#print axioms actual_native_bishop_Cayley_height_deficit_geometry
end CannasHarness.Smooth.Ch11HoferNativeBoundary
