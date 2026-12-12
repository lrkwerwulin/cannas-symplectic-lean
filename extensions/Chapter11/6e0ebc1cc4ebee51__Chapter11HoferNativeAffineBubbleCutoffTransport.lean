import CannasHarness.Chapter11HoferNativeAffineBubbleCoordinates
import CannasHarness.Chapter11HoferNativeLogPolarCutoffNaturality

/-! Exact CR and all-cutoff energy preservation under an orientation
preserving affine reparametrization and real-coordinate recentering,
on the actual preimage of an arbitrary open source. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeBubbleProjection (u : P→M) (b : P) (r : ℝ) : P→M :=
  u∘nativeBubbleAffine b r
def nativeBubbleHeight (a : P→ℝ) (b : P) (r shift : ℝ) : P→ℝ :=
  fun z=>a (nativeBubbleAffine b r z)-shift

theorem native_bubble_open_preimage (b : P) (r : ℝ) {U : Set P} (hU : IsOpen U) :
    IsOpen (nativeBubbleAffine b r ⁻¹' U) :=
  hU.preimage (native_bubble_affine_smooth b r).continuous

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bubble_projection_smoothOn (u : P→M) {U : Set P}
    (hu : ContMDiffOn IP IE ∞ u U) (b : P) (r : ℝ) :
    ContMDiffOn IP IE ∞ (nativeBubbleProjection u b r) (nativeBubbleAffine b r ⁻¹' U) :=
  hu.comp (native_bubble_affine_smooth b r).contMDiff.contMDiffOn (fun _ h=>h)

theorem native_bubble_height_smoothOn (a : P→ℝ) {U : Set P}
    (ha : ContDiffOn ℝ ∞ a U) (b : P) (r shift : ℝ) :
    ContDiffOn ℝ ∞ (nativeBubbleHeight a b r shift) (nativeBubbleAffine b r ⁻¹' U) :=
  (ha.comp (native_bubble_affine_smooth b r).contDiffOn (fun _ h=>h)).sub contDiffOn_const

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bubble_actual_columns (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (b : P) (r shift : ℝ) (z : P) (hz : nativeBubbleAffine b r z∈U) (v : P) :
    mfderiv IP IE (nativeBubbleProjection u b r) z v =
        r • (mfderiv IP IE u (nativeBubbleAffine b r z) v) ∧
    fderiv ℝ (nativeBubbleHeight a b r shift) z v =
        r*(fderiv ℝ a (nativeBubbleAffine b r z) v) := by
  let T := nativeBubbleAffine b r
  have hT := native_bubble_affine_hasFDerivAt b r z
  have hU' := ((hu _ hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hA := ((ha _ hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  let D : P→L[ℝ]E := mfderiv IP IE u (T z)
  have hDu : (show P→L[ℝ]E from mfderiv IP IE (nativeBubbleProjection u b r) z)=
      D.comp (nativeBubbleAffineDerivative r) :=
    (hU'.hasMFDerivAt.comp z hT.hasMFDerivAt).mfderiv
  have hDa : fderiv ℝ (nativeBubbleHeight a b r shift) z=
      (fderiv ℝ a (T z)).comp (nativeBubbleAffineDerivative r) :=
    ((hA.hasFDerivAt.comp z hT).sub_const shift).fderiv
  have hV : nativeBubbleAffineDerivative r v=r • v := rfl
  constructor
  · have h := congrArg (fun L : P→L[ℝ]E=>L v) hDu
    change _=D (nativeBubbleAffineDerivative r v) at h
    rw [hV,map_smul] at h
    exact h
  · rw [hDa,ContinuousLinearMap.comp_apply,hV,map_smul,smul_eq_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem contact_one_smul (α : Form E M 1) (p : M) (r : ℝ) (v : E) :
    Form.eval₁ α p (r • v)=r*Form.eval₁ α p v := by
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  change B (![r • v] : Fin 1→E)=r*B ![v]
  have h : (![r • v] : Fin 1→E)=(fun i=>(fun _ : Fin 1=>r) i • (![v] : Fin 1→E) i) := by
    funext i
    fin_cases i
    rfl
  rw [h,B.map_smul_univ]
  simp [smul_eq_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem contact_two_smul (β : Form E M 2) (p : M) (r : ℝ) (v w : E) :
    Form.eval₂ β p (r • v) (r • w)=r^2*Form.eval₂ β p v w := by
  let B : E [⋀^Fin 2]→L[ℝ]ℝ := β p
  change B (![r • v,r • w] : Fin 2→E)=r^2*B ![v,w]
  have h : (![r • v,r • w] : Fin 2→E)=(fun i=>(fun _ : Fin 2=>r) i • (![v,w] : Fin 2→E) i) := by
    funext i
    fin_cases i <;> rfl
  rw [h,B.map_smul_univ]
  simp [smul_eq_mul,pow_two]

theorem native_bubble_actual_CR_invariance
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (b : P) (r shift : ℝ) (z : P) (hz : nativeBubbleAffine b r z∈U)
    (hCR : CylindricalCRAt α R (J (u (nativeBubbleAffine b r z))) u a (nativeBubbleAffine b r z)) :
    CylindricalCRAt α R (J (nativeBubbleProjection u b r z))
      (nativeBubbleProjection u b r) (nativeBubbleHeight a b r shift) z := by
  obtain ⟨hUS,hAS⟩ := native_bubble_actual_columns u a hU hu ha b r shift z hz domainS
  obtain ⟨hUT,hAT⟩ := native_bubble_actual_columns u a hU hu ha b r shift z hz domainT
  let p := u (nativeBubbleAffine b r z)
  constructor
  · rw [hAS,hUT,contact_one_smul]
    exact congrArg (r*·) hCR.real_s
  · rw [hAT,hUS,contact_one_smul]
    exact (congrArg (r*·) hCR.real_t).trans (mul_neg _ _)
  · rw [hUT,hUS,map_smul,map_smul]
    let D : P→L[ℝ]E := mfderiv IP IE u (nativeBubbleAffine b r z)
    change r • (reebProjection α R p (D domainT)) =
      J p (r • reebProjection α R p (D domainS))
    rw [(J p).map_smul]
    exact congrArg (r • ·) hCR.horizontal_t

theorem native_bubble_cutoff_density_transport
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (b : P) (r shift : ℝ) (c : AdmissibleHoferCutoff)
    (z : P) (hz : nativeBubbleAffine b r z∈U) :
    actualHoferDensity α (nativeBubbleProjection u b r) (nativeBubbleHeight a b r shift) c.toFun z =
      r^2*actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun (nativeBubbleAffine b r z) := by
  let T := nativeBubbleAffine b r
  let V := T ⁻¹' U
  let u' := nativeBubbleProjection u b r
  let a' := nativeBubbleHeight a b r shift
  let c' := nativeShiftedHoferCutoff c shift
  have hV : IsOpen V := native_bubble_open_preimage b r hU
  have hu' : ContMDiffOn IP IE ∞ u' V := native_bubble_projection_smoothOn u hu b r
  have ha' : ContDiffOn ℝ ∞ a' V := native_bubble_height_smoothOn a ha b r shift
  have ha'D := ((ha' z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have haD := ((ha _ hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hp : u' z=u (T z) := rfl
  have hv : a' z=a (T z)-shift := rfl
  have hcv : c'.toFun (a (T z))=c.toFun (a' z) := rfl
  have hcd : deriv c'.toFun (a (T z))=deriv c.toFun (a' z) :=
    native_cutoff_height_shift_derivative c shift (a (T z))
  obtain ⟨hUS,hAS⟩ := native_bubble_actual_columns u a hU hu ha b r shift z hz domainS
  obtain ⟨hUT,hAT⟩ := native_bubble_actual_columns u a hU hu ha b r shift z hz domainT
  change actualHoferDensity α u' a' c.toFun z=r^2*actualHoferDensity α u a c'.toFun (T z)
  unfold actualHoferDensity
  rw [actual_cutoff_pullback_exterior_pair α hα u' hV hu' a' c.toFun z hz ha'D
    (c.smooth.differentiable (by simp) (a' z)) domainS domainT,
    actual_cutoff_pullback_exterior_pair α hα u hU hu a c'.toFun (T z) hz haD
    (c'.smooth.differentiable (by simp) (a (T z))) domainS domainT]
  rw [hUS,hUT,hAS,hAT,hp,hcv,hcd,contact_one_smul,contact_one_smul,contact_two_smul]
  ring

/-- Exact preservation of the literal supremum, with no prior energy
bound, by actual change of variables and the bijective cutoff shift. -/
theorem actual_native_bubble_affine_hofer_energy_eq
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (b : P) (r shift : ℝ) (hr : 0<r) :
    actualOpenDomainHoferEnergy α (nativeBubbleProjection u b r) (nativeBubbleHeight a b r shift)
      (nativeBubbleAffine b r ⁻¹' U) = actualOpenDomainHoferEnergy α u a U := by
  let T := nativeBubbleAffine b r
  let K (c : AdmissibleHoferCutoff) : ℝ≥0∞ :=
    ∫⁻ z in (T ⁻¹' U),ENNReal.ofReal
      (actualHoferDensity α (nativeBubbleProjection u b r) (nativeBubbleHeight a b r shift) c.toFun z) ∂volume
  let W (c : AdmissibleHoferCutoff) : ℝ≥0∞ :=
    ∫⁻ z in U,ENNReal.ofReal (actualHoferDensity α u a c.toFun z) ∂volume
  have hK (c : AdmissibleHoferCutoff) : K c = W (nativeShiftedHoferCutoff c shift) := by
    unfold K W
    calc
      _ = ∫⁻ z in (T ⁻¹' U), ENNReal.ofReal (r^2)*
          ENNReal.ofReal (actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun (T z)) ∂volume := by
        apply setLIntegral_congr_fun (native_bubble_open_preimage b r hU).measurableSet
        intro z hz
        change ENNReal.ofReal (actualHoferDensity α (nativeBubbleProjection u b r)
          (nativeBubbleHeight a b r shift) c.toFun z)=_
        rw [native_bubble_cutoff_density_transport α hα u a hU hu ha b r shift c z hz,
          ENNReal.ofReal_mul (sq_nonneg r)]
      _ = _ := native_bubble_affine_lintegral b hr.ne' hU.measurableSet (fun z=>
        ENNReal.ofReal (actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun z))
  change (⨆ c, K c)=(⨆ c, W c)
  apply le_antisymm
  · exact iSup_le (fun c=>(hK c).le.trans (le_iSup W (nativeShiftedHoferCutoff c shift)))
  · apply iSup_le
    intro c
    obtain ⟨c₀,hc₀⟩ := native_shifted_hofer_cutoff_surjective shift c
    exact ((hK c₀).trans (congrArg W hc₀)).ge.trans (le_iSup K c₀)

#print axioms native_bubble_actual_columns
#print axioms native_bubble_actual_CR_invariance
#print axioms native_bubble_cutoff_density_transport
#print axioms actual_native_bubble_affine_hofer_energy_eq
end CannasHarness.Smooth.Ch11HoferNativeBubble
