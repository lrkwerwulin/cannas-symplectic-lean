import CannasHarness.Chapter11HoferNativeActualBishopBoundaryLocalInjection
import CannasHarness.Chapter11HoferNativeRoundBoundaryPoissonWeight

/-! The closed Euclidean original round collar and the exact
relative full-disk inverse-image equality, from boundary
embedding and the signed Lemma 19 data. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26500000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "γ" => nativeHoferEuclideanRadius

def nativeHoferActualRoundClosedCollar (r ε : ℝ) : Set P :=
  nativeHoferClosedUpperCollar (nativeHoferRoundClosedDisk r) γ r ε

theorem native_hofer_actual_round_disk_radius_bounded {r : ℝ} (hr : 0≤r) :
    ∀ x∈nativeHoferRoundClosedDisk r,γ x≤r := by
  intro x hx
  apply (sq_le_sq₀ (show 0≤γ x from norm_nonneg _) hr).mp
  rw [←native_hofer_native_radius_sq_eq_euclidean]
  exact hx

theorem native_hofer_actual_round_disk_top_face_is_true_circle {r : ℝ} (hr : 0≤r) :
    nativeHoferRoundClosedDisk r∩{x|γ x=r}=nativeRoundBoundary r := by
  ext x
  constructor
  · rintro ⟨_,hx⟩
    change nativeHoferRadiusSq x=r^2
    rw [native_hofer_native_radius_sq_eq_euclidean,show γ x=r from hx]
  · intro hx
    refine ⟨(show nativeHoferRadiusSq x=r^2 from hx).le,?_⟩
    apply (sq_eq_sq₀ (show 0≤γ x from norm_nonneg _) hr).mp
    rw [←native_hofer_native_radius_sq_eq_euclidean]
    exact hx

theorem native_hofer_actual_round_radius_strict_mem_open {r : ℝ} (hr : 0≤r) (x : P) (hx : γ x<r) :
    x∈nativeHoferRoundDisk r := by
  change nativeHoferRadiusSq x<r^2
  rw [native_hofer_native_radius_sq_eq_euclidean]
  exact (sq_lt_sq₀ (show 0≤γ x from norm_nonneg _) hr).mpr hx

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_closed_round_collar_isolated_embedding_of_boundary_embedding
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (hB : IsEmbedding (fun x : nativeRoundBoundary r=>F.projection n x.val))
    {εmax : ℝ} (hεmax : 0<εmax) :
    ∃ ε>0,ε<εmax ∧
      IsEmbedding (fun x : nativeHoferActualRoundClosedCollar r ε=>(F.height n x.val,F.projection n x.val)) ∧
      nativeHoferRoundClosedDisk r∩(fun z=>(F.height n z,F.projection n z)) ⁻¹'
        ((fun z=>(F.height n z,F.projection n z)) '' nativeHoferActualRoundClosedCollar r ε)=
        nativeHoferActualRoundClosedCollar r ε := by
  let A := nativeHoferRoundClosedDisk r
  let a := F.height n
  let u := F.projection n
  let f : P→ℝ×M := fun z=>(a z,u z)
  have hA := native_hofer_round_closed_disk_isCompact hr.le
  have hTop : ∀ x∈A,γ x≤r := native_hofer_actual_round_disk_radius_bounded hr.le
  have hFace : A∩{x|γ x=r}=nativeRoundBoundary r :=
    native_hofer_actual_round_disk_top_face_is_true_circle hr.le
  have ha : ContinuousOn a A := (F.height_smooth n).continuousOn.mono (F.roundClosed_subset n)
  have hu : ContinuousOn u A := (F.projection_smooth n).continuousOn.mono (F.roundClosed_subset n)
  have hf : ContinuousOn f A := ha.prodMk hu
  have hBoundInj : InjOn f (A∩{x|γ x=r}) := by
    rw [hFace]
    intro x hx y hy hxy
    exact congrArg Subtype.val (hB.injective
      (show (fun z : nativeRoundBoundary r=>u z.val) ⟨x,hx⟩=
        (fun z : nativeRoundBoundary r=>u z.val) ⟨y,hy⟩ from congrArg Prod.snd hxy))
  have hLocal : ∀ x∈A,γ x=r→∃ V : Set P,IsOpen V ∧ x∈V ∧ InjOn f V := by
    intro x hx hradius
    have hx' : x∈A∩{x|γ x=r} := ⟨hx,hradius⟩
    rw [hFace] at hx'
    exact actual_native_bishop_nonconstant_true_boundary_has_open_lift_local_injectivity
      F hr hα hX hPos n hNC x hx'
  obtain ⟨η,hη,hInj⟩ := native_hofer_actual_locally_injective_top_face_yields_uniform_closed_collar
    hA native_hofer_euclidean_radius_continuous hTop hf hBoundInj hLocal
  have hLevel (x : P) (hx : x∈A) (hradius : γ x=r) : a x=F.boundaryHeight n := by
    have hx' : x∈A∩{x|γ x=r} := ⟨hx,hradius⟩
    rw [hFace] at hx'
    exact F.disk_constant_height n x hx'
  have hStrict (x : P) (_hx : x∈A) (hradius : γ x<r) : a x<F.boundaryHeight n :=
    actual_native_bishop_nonconstant_original_round_height_strict_below_boundary F hr hα hX hPos n hNC
      x (native_hofer_actual_round_radius_strict_mem_open hr.le x hradius)
  exact native_hofer_actual_height_gap_shrinks_closed_collar_to_isolated_embedding hA
    native_hofer_euclidean_radius_continuous hTop ha hLevel hStrict hf
    (fun h=>congrArg Prod.fst h) hη hInj hεmax

#print axioms native_hofer_actual_round_disk_radius_bounded
#print axioms native_hofer_actual_round_disk_top_face_is_true_circle
#print axioms native_hofer_actual_round_radius_strict_mem_open
#print axioms actual_native_bishop_original_closed_round_collar_isolated_embedding_of_boundary_embedding
end CannasHarness.Smooth.Ch11HoferNativeBubble
