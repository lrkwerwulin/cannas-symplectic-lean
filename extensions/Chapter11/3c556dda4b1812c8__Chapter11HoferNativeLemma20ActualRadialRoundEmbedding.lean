import CannasHarness.Chapter11HoferNativeLemma20ActualRadialContact
import CannasHarness.Chapter11HoferNativeBishopCayleyCommonAngle
import CannasHarness.Chapter11HoferNativeLemma19SingleRoundDisk

/-! The literal true round boundary, not an interval standing in for
it, embeds when its actual normalized angular increment is +1 in
the fixed radial characteristic filling. The general foliation
comparison of Hofer's Lemma 20 is not presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy
  Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "e" => Complex.equivRealProdCLM.symm
local notation "k" => nativeHoferTurn

theorem native_hofer_actual_round_boundary_has_one_turn_parameter
    {r : ℝ} (hr : 0<r) {z : P} (hz : z∈nativeRoundBoundary r) :
    ∃ t∈Ioc (0:ℝ) 1,nativeHoferCircle r t=z := by
  let w := e z
  let a := Complex.arg w
  let t := (a+Real.pi)/k
  have hk := native_hofer_turn_pos
  have hNorm : ‖w‖=r := by
    apply le_antisymm
    · apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
      rw [←show nativeHoferRadiusSq z=‖w‖^2 from native_round_radius_sq_of_prod z]
      exact (show nativeHoferRadiusSq z=r^2 from hz).le
    · apply (sq_le_sq₀ hr.le (norm_nonneg _)).mp
      rw [←show nativeHoferRadiusSq z=‖w‖^2 from native_round_radius_sq_of_prod z]
      exact (show nativeHoferRadiusSq z=r^2 from hz).ge
  have ht : t∈Ioc (0:ℝ) 1 := by
    constructor
    · exact div_pos (by have hn := Complex.neg_pi_lt_arg w; change 0<a+Real.pi; linarith only [hn]) hk
    · refine (div_le_iff₀ hk).mpr ?_
      change a+Real.pi≤1*(2*Real.pi)
      have ha : a≤Real.pi := Complex.arg_le_pi w
      linarith only [ha]
  have hAng : k*t-Real.pi=a := by
    dsimp [t]
    rw [mul_comm k,div_mul_cancel₀ _ hk.ne']
    ring
  have hRep : (r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)=w := by
    rw [←hNorm]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hwR : w.re=z.1 := by simp [w,Complex.equivRealProdCLM_symm_apply]
  have hwI : w.im=z.2 := by simp [w,Complex.equivRealProdCLM_symm_apply]
  refine ⟨t,ht,?_⟩
  rw [nativeHoferCircle,hAng]
  apply Prod.ext
  · have h := congrArg Complex.re hRep
    change r*Real.cos a=z.1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re,hwR] using h
  · have h := congrArg Complex.im hRep
    change r*Real.sin a=z.2
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.exp_ofReal_mul_I_im,hwI] using h

theorem native_hofer_actual_round_boundary_isCompact_for_angle {r : ℝ} (hr : 0≤r) :
    IsCompact (nativeRoundBoundary r) :=
  (native_hofer_round_closed_disk_isCompact hr).of_isClosed_subset
    (isClosed_eq native_hofer_radius_sq_continuous continuous_const)
    (fun _ hz=>(show nativeHoferRadiusSq _=r^2 from hz).le)

theorem native_hofer_actual_radial_filling_loop_is_one_periodic (g : P→P) (r : ℝ) :
    Function.Periodic (nativeHoferRadialActualFillingPath g r) 1 := by
  intro t
  unfold nativeHoferRadialActualFillingPath
  rw [(native_hofer_fixed_circle_one_period r).1 t]

theorem actual_native_hofer_lemma20_radial_filling_true_round_boundary_embedding
    (g : P→P) {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    {r : ℝ} (hr : 0<r) (hB : nativeRoundBoundary r⊆V)
    (hp : ∀ t,0<Form.eval₁ α (ι (g (nativeHoferCircle r t)))
      (mfderiv IR IS (ι∘(g∘nativeHoferCircle r)) t (1:ℝ)))
    (hW : nativeHoferLoopActualWinding (nativeHoferRadialActualFillingPath g r)
      (nativeHoferRadialActualFillingPathVelocity g r)=1) :
    IsEmbedding (fun z : nativeRoundBoundary r=>ι (g z.val)) := by
  let q := nativeHoferRadialActualFillingPath g r
  let dq := nativeHoferRadialActualFillingPathVelocity g r
  have hC (t : ℝ) : nativeHoferCircle r t∈V := hB (native_hofer_circle_radius_sq r t)
  have hq (t : ℝ) : HasDerivAt q (dq t) t := native_hofer_radial_actual_complex_filling_velocity hV hg (hC t)
  have hc : Continuous dq := native_hofer_radial_actual_complex_filling_velocity_continuous hV hg hC
  obtain ⟨hN,hPos⟩ := native_hofer_S3_actual_radial_filling_loop_positive_angle hV hg hC hp
  have hI := native_hofer_loop_positive_winding_one_actual_loop_injOn hq hc hN hPos hW
  letI : CompactSpace (nativeRoundBoundary r) :=
    isCompact_iff_compactSpace.mp (native_hofer_actual_round_boundary_isCompact_for_angle hr.le)
  have hCon : Continuous (fun z : nativeRoundBoundary r=>g z.val) :=
    continuousOn_iff_continuous_restrict.mp (hg.continuousOn.mono hB)
  refine (Continuous.isClosedEmbedding
    (native_hofer_S3_plane_projection_smooth.continuous.comp hCon) ?_).isEmbedding
  intro x y hxy
  have hG := native_bishop_standard_S3_affine_filling_injective hxy
  obtain ⟨s,hs,hS⟩ := native_hofer_actual_round_boundary_has_one_turn_parameter hr x.property
  obtain ⟨t,ht,hT⟩ := native_hofer_actual_round_boundary_has_one_turn_parameter hr y.property
  have hqXY : q s=q t := by
    change e (g (nativeHoferCircle r s))=e (g (nativeHoferCircle r t))
    rw [hS,hT]
    exact congrArg (fun v : P=>e v) hG
  exact Subtype.ext (hS.symm.trans ((congrArg (nativeHoferCircle r) (hI hs ht hqXY)).trans hT))

theorem actual_native_hofer_lemma20_actual_radial_bishop_boundary_winding_one_embedded
    {X : SmoothVectorField E₃ S} {J : S→E₃→L[ℝ]E₃} {K : Set P} {r : ℝ}
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : (α).IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (hW : nativeHoferLoopActualWinding (nativeHoferRadialActualFillingPath (F.filling n) r)
      (nativeHoferRadialActualFillingPathVelocity (F.filling n) r)=1) :
    IsEmbedding (fun z : nativeRoundBoundary r=>F.projection n z.val) := by
  let c := nativeHoferCircle r
  let g := F.filling n
  let u := F.projection n
  have hEq (z : P) (hz : z∈nativeRoundBoundary r) : u z=ι (g z) :=
    F.boundary_filling n z hz
  have hComp : u∘c=ι∘(g∘c) := funext (fun t=>hEq (c t) (native_hofer_circle_radius_sq r t))
  have hP (t : ℝ) :
      0<Form.eval₁ α (ι (g (c t))) (mfderiv IR IS (ι∘(g∘c)) t (1:ℝ)) := by
    let D := fun f : ℝ→S=>(show E₃ from mfderiv IR IS f t (1:ℝ))
    have hPair : (u (c t),D (u∘c))=(ι (g (c t)),D (ι∘(g∘c))) :=
      Prod.ext (hEq (c t) (native_hofer_circle_radius_sq r t)) (congrArg D hComp)
    have hCE := congrArg (fun p : S×E₃=>Form.eval₁ α p.1 p.2) hPair
    have hOld : 0<Form.eval₁ α (u (c t)) (D (u∘c)) :=
      (actual_native_bishop_nonconstant_original_boundary_contact_strict_and_immersed
        F hr hα hX hPos n hNC t).1
    exact hOld.trans_le hCE.le
  have hV : nativeRoundBoundary r⊆F.neighborhood n := fun _ hz=>
    F.roundClosed_subset n (show nativeHoferRadiusSq _≤r^2 from (show nativeHoferRadiusSq _=r^2 from hz).le)
  have hEmb := actual_native_hofer_lemma20_radial_filling_true_round_boundary_embedding
    g (F.isOpen_neighborhood n) (F.filling_smooth n) hr hV hP hW
  have hFun : (fun z : nativeRoundBoundary r=>u z.val)=(fun z : nativeRoundBoundary r=>ι (g z.val)) :=
    funext (fun z=>hEq z.val z.property)
  exact hFun.symm ▸ hEmb

#print axioms native_hofer_actual_round_boundary_has_one_turn_parameter
#print axioms native_hofer_actual_round_boundary_isCompact_for_angle
#print axioms native_hofer_actual_radial_filling_loop_is_one_periodic
#print axioms actual_native_hofer_lemma20_radial_filling_true_round_boundary_embedding
#print axioms actual_native_hofer_lemma20_actual_radial_bishop_boundary_winding_one_embedded
end CannasHarness.Smooth.Ch11HoferNativeBubble
