import CannasHarness.Chapter11HoferNativeSamePositiveDepthMovingHorizontalScale
import CannasHarness.Chapter11HoferNativeBishopHorizontalizedTangentContinuity
import CannasHarness.Chapter11HoferNativeObservedBoundsFromStrictJ

/-! A global uniform upper bound for the actual horizontal scalar density
on the original members of the same unweighted blow-up selection.
The compactness used here is compactness of the finite-dimensional
native tangent ray representatives of the already fixed compact target,
not compactness of curves, and the observing derivative is injective. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "TB" => TangentBundle IE M
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {j : M→V}

theorem native_hofer_actual_contact_horizontal_quadratic_le_observed_speed_squared
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hj : ContMDiff IE IV ∞ j) (hInj : ∀ p,Injective (mfderiv IE IV j p)) :
    ∃ C≥0,∀ (p : M) (v : E),
      let ξ := reebProjection α X p v
      |Form.eval₂ (Form.exteriorDerivative α) p ξ (J p ξ)|≤C*‖(show V from mfderiv IE IV j p v)‖^2 := by
  let J₀ := nativeBishopHorizontalizedJ α X J
  let Q := nativeHorizontalJQuadratic α J₀
  let N := nativeBishopAffineObservedSpeed (E:=E) j
  have hQ : Continuous Q := native_horizontal_J_quadratic_continuous α hα J₀
    (native_bishop_actual_horizontalized_total_J_continuous α X J hJs)
  have hN : Continuous N := native_bishop_affine_observed_speed_continuous j hj
  have hNe (p : M) (v : E) (hv : v≠0) : 0<N (⟨p,v⟩ : TB) := by
    change 0<‖(show V from mfderiv IE IV j p v)‖
    refine norm_pos_iff.mpr ?_
    intro he
    exact hv (hInj p (he.trans (map_zero _).symm))
  have hEq (p : M) (v : E) :
      Q (⟨p,v⟩ : TB)=Form.eval₂ (Form.exteriorDerivative α) p (reebProjection α X p v)
        (J p (reebProjection α X p v)) := by
    let w := J p (reebProjection α X p v)
    have hw : Form.eval₁ α p w=0 := hJ p _ (reebProjection_in_contact_plane α X hX p v)
    have hProj : reebProjection α X p w=w := by rw [reebProjection_apply,hw,zero_smul,sub_zero]
    change Form.eval₂ (Form.exteriorDerivative α) p v w=_
    rw [exterior_eq_on_reeb_projected_pair α X hX p v w,hProj]
  obtain ⟨D,hD,hDnz,hRep⟩ := native_compact_tangent_ray_representatives (E:=E) (M:=M)
  let u := fun z : TB=>|Q z|/(N z)^2
  have hU : ContinuousOn u D := (hQ.abs.continuousOn).div (hN.pow 2).continuousOn
    (fun z hz=>(sq_pos_of_pos (hNe z.proj z.2 (hDnz z hz))).ne')
  obtain ⟨m,hm⟩ := (hD.image_of_continuousOn hU).bddAbove
  let C := max 0 m
  have hC : 0≤C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro p v
  change |Form.eval₂ (Form.exteriorDerivative α) p (reebProjection α X p v)
    (J p (reebProjection α X p v))|≤C*(N (⟨p,v⟩ : TB))^2
  rw [←hEq]
  by_cases hv : v=0
  · subst v
    have hZero := native_horizontal_J_quadratic_smul α J₀ p 0 (0:E)
    change Q (⟨p,(0:ℝ) • (0:E)⟩ : TB)=0^2*Q (⟨p,0⟩ : TB) at hZero
    rw [zero_smul,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at hZero
    rw [hZero,abs_zero]
    exact mul_nonneg hC (sq_nonneg _)
  · obtain ⟨a,w,ha,hw,he⟩ := hRep p v hv
    have hUpper : u (⟨p,w⟩ : TB)≤C :=
      (hm (show u (⟨p,w⟩ : TB)∈u '' D from ⟨_,hw,rfl⟩)).trans (le_max_right _ _)
    have hPre : |Q (⟨p,w⟩ : TB)|≤C*(N (⟨p,w⟩ : TB))^2 :=
      (div_le_iff₀ (sq_pos_of_pos (hNe p w (hDnz _ hw)))).mp hUpper
    have hQscale : Q (⟨p,a • w⟩ : TB)=a^2*Q (⟨p,w⟩ : TB) :=
      native_horizontal_J_quadratic_smul α J₀ p a w
    have hNscale : N (⟨p,a • w⟩ : TB)=a*N (⟨p,w⟩ : TB) :=
      native_bishop_affine_observed_speed_smul j p a w ha.le
    rw [he,hQscale,hNscale,abs_mul,abs_of_nonneg (sq_nonneg a),mul_pow]
    calc
      _≤a^2*(C*(N (⟨p,w⟩ : TB))^2) := mul_le_mul_of_nonneg_left hPre (sq_nonneg a)
      _=C*(a^2*(N (⟨p,w⟩ : TB))^2) := by ring

theorem actual_native_bishop_same_selected_original_horizontal_density_scale_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hj : ContMDiff IE IV ∞ j) (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (S : NativeHoferUnweightedDiskSelection r
       (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
         (F.projection n) (F.height n))) :
    ∃ B≥0,∀ n,∀ y∈nativeHoferRoundClosedDisk r,
      |nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection (n+S.tail)) y|
        ≤B/(S.scale n)^2 := by
  obtain ⟨C,hC,hQuad⟩ := native_hofer_actual_contact_horizontal_quadratic_le_observed_speed_squared
    hα hX hJ hJs hj hInj
  refine ⟨4*C,by positivity,?_⟩
  intro n y hy
  let u := F.projection (n+S.tail)
  let a := F.height (n+S.tail)
  let ρ := S.scale n
  let N := nativeBishopAffineObservedSpeed (E:=E) j
  let v := mfderiv IP IE u y domainS
  let w := N (⟨u y,v⟩ : TB)
  have hW : 0≤w := norm_nonneg _
  have hρ : 0<ρ := S.scale_pos n
  have hColumn : w≤nativeBubbleColumnSize N u a y domainS := le_add_of_nonneg_left (norm_nonneg _)
  have hSize : w≤nativeBubbleGradientSize N u a y :=
    hColumn.trans (le_max_left _ _)
  have hNorm : ρ*w≤2 := (mul_le_mul_of_nonneg_left hSize hρ.le).trans (S.full_closed_disk_cap n y hy)
  have hObs : w≤2/ρ := (le_div_iff₀ hρ).mpr (mul_comm ρ w ▸ hNorm)
  change |nativeHalfHorizontalDensity α X (fun p v=>J p v) u y|≤(4*C)/ρ^2
  calc
    _≤C*w^2 := hQuad (u y) v
    _≤C*(2/ρ)^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hW (by positivity)).mpr hObs) hC
    _=(4*C)/ρ^2 := by rw [div_pow]; ring

#print axioms native_hofer_actual_contact_horizontal_quadratic_le_observed_speed_squared
#print axioms actual_native_bishop_same_selected_original_horizontal_density_scale_cap
end CannasHarness.Smooth.Ch11HoferNativeBubble

