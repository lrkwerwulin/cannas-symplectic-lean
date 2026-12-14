import CannasHarness.Chapter11HoferNativeBishopCayleyCommonAngle

/-! Actual contact pullback in one fixed original angular coordinate.
The signed density transforms by the true positive derivative; only
the actual disk maximum principle supplies nonnegativity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch27ActualPullback Ch11HoferEnergy Ch11HoferNativeDisk
open Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHoferOriginalAngleContactDensity (α : Form E M 1) (u : P→M)
    (r : ℝ) : ℝ→ℝ :=
  nativeHoferOriginalArcContactDensity α u (nativeHoferCircle r)

def nativeHoferFixedAngleActionMeasure (α : Form E M 1) (u : P→M)
    (r : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
    (fun s=>ENNReal.ofReal (nativeHoferOriginalAngleContactDensity α u r s))

def nativeHoferOriginalFixedAngleCircleMeasure (α : Form E M 1) (u : P→M)
    (r : ℝ) : Measure P :=
  Measure.map (nativeHoferCircle r) (nativeHoferFixedAngleActionMeasure α u r)

omit [IsManifold IE ∞ M] in
theorem actual_native_Cayley_seam_contact_density_changes_by_positive_angle_velocity
    (α : Form E M 1) (u : P→M) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (hD : nativeHoferRoundClosedDisk r⊆U)
    (q : ℂ) (hq : ‖q‖=1) (t : ℝ) :
    let e := nativeHoferOriginalCayleySeamArc r ρ q
    let φ := nativeHoferCayleyAngle r ρ q
    nativeHoferOriginalArcContactDensity α u e t=
      nativeHoferCayleyAngleVelocity r ρ t*nativeHoferOriginalAngleContactDensity α u r (φ t) := by
  classical
  let γ := nativeHoferCircle r
  let φ := nativeHoferCayleyAngle r ρ q
  let d := nativeHoferCayleyAngleVelocity r ρ t
  have hθ := (native_hofer_Cayley_angle_velocity_range hr hρ q).2.2.1 t
  have hAt : γ (φ t)∈U := hD (native_hofer_circle_in_closed_disk r (φ t))
  have huAt := ((hu _ hAt).contMDiffAt (hU.mem_nhds hAt)).mdifferentiableAt (by simp)
  have hγ := (native_hofer_circle_velocity_hasDerivAt r (φ t)).hasFDerivAt.hasMFDerivAt
  have huγ := huAt.hasMFDerivAt.comp (φ t) hγ
  have hComp := (huγ.mdifferentiableAt.hasMFDerivAt.comp t hθ.2.hasFDerivAt.hasMFDerivAt).mfderiv
  have he := native_hofer_Cayley_seam_is_actual_common_angle r ρ q hq
  let X : ℝ→L[ℝ]E := mfderiv IR IE (u∘γ) (φ t)
  have hX : mfderiv IR IE (u∘(γ∘φ)) t (1:ℝ)=d • X (1:ℝ) := by
    have h := congrArg (fun Λ : ℝ→L[ℝ]E=>Λ (1:ℝ)) hComp
    change mfderiv IR IE (u∘(γ∘φ)) t (1:ℝ)=
      X ((ContinuousLinearMap.toSpanSingleton ℝ d) (1:ℝ)) at h
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at h
    calc
      _=X d := h
      _=_ := by rw [←map_smul]; congr 1; simp [smul_eq_mul]
  unfold nativeHoferOriginalAngleContactDensity nativeHoferOriginalArcContactDensity
  rw [he]
  change Form.eval₁ α (u (γ (φ t))) (mfderiv IR IE (u∘(γ∘φ)) t (1:ℝ)) =
    d*Form.eval₁ α (u (γ (φ t))) (X (1:ℝ))
  rw [hX]
  let v := X (1:ℝ)
  let Ξ : E [⋀^Fin 1]→L[ℝ]ℝ := α (u (γ (φ t)))
  change Ξ (![d • v])=d*Ξ (![v])
  have hv : (![d • v] : Fin 1→E)=Function.update (![v]) (0:Fin 1) (d • v) := by
    funext i
    fin_cases i
    simp
  have hv' : Function.update (![v] : Fin 1→E) 0 v=![v] := by
    funext i
    fin_cases i
    simp
  rw [hv,Ξ.map_update_smul,hv',smul_eq_mul]

theorem actual_native_fixed_angle_contact_density_continuous_periodic
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (r : ℝ) (hD : nativeHoferRoundClosedDisk r⊆U) :
    let d := nativeHoferOriginalAngleContactDensity α u r
    Continuous d ∧ Function.Periodic d 1 := by
  let γ := nativeHoferCircle r
  let v := nativeHoferCircleVelocity r
  let d := nativeHoferOriginalAngleContactDensity α u r
  let B : PlaneOneCoefficients := Form.pullback (E:=P) u α
  have hG : Continuous γ := continuous_iff_continuousAt.mpr fun t=>
    (native_hofer_circle_velocity_hasDerivAt r t).continuousAt
  have hV : Continuous v :=
    native_hofer_circle_velocity_continuous.comp (continuous_const.prodMk continuous_id)
  have hP (t : ℝ) : d t=nativePlaneCoefficient B (v t) (γ t) := by
    have ht := hD (native_hofer_circle_in_closed_disk r t)
    change Form.eval₁ α (u (γ t)) (mfderiv IR IE (u∘γ) t (1:ℝ))=_
    rw [native_hofer_disk_boundary_actual_column u hU hu r t ht]
    have H := actual_cutoff_plane_coefficient_eval α u (fun _=>0) (fun _=>1) (γ t) (v t)
    have hB₀ : actualCutoffPullback α u (fun _=>0) (fun _=>1)=B := by
      funext z
      simp [actualCutoffPullback,B]
    rw [hB₀,one_mul] at H
    exact H.symm
  have hEq : d=fun t=>nativePlaneCoefficient B (v t) (γ t) := funext hP
  obtain ⟨hγper,hvper⟩ := native_hofer_fixed_circle_one_period r
  refine ⟨?_,fun t=>?_⟩
  · change Continuous d
    rw [hEq]
    refine continuous_iff_continuousAt.mpr fun t=>?_ 
    have hB := actual_local_pullback_contDiffAt α hα u hU hu (γ t)
      (hD (native_hofer_circle_in_closed_disk r t))
    have hB' : ContinuousAt B (γ t) := hB.continuousAt
    have hVel : Continuous (fun s : ℝ=>(![v s] : Fin 1→P)) := by
      apply continuous_pi
      intro i
      fin_cases i
      exact hV
    change ContinuousAt (fun s=>B (γ s) ![v s]) t
    exact (hB'.comp hG.continuousAt).eval hVel.continuousAt
  · change d (t+1)=d t
    have hγt : γ (t+1)=γ t := hγper t
    have hvt : v (t+1)=v t := hvper t
    rw [hP,hP,hγt,hvt]

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_fixed_angle_contact_density_nonnegative
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) :
    ∀ t∈Icc (0:ℝ) 1,0≤nativeHoferOriginalAngleContactDensity α (F.projection n) r t := by
  let e := nativeHoferOriginalCayleySeamArc r 1 1
  let d := nativeHoferOriginalAngleContactDensity α (F.projection n) r
  let φ := nativeHoferCayleyAngle r 1 1
  have hb0 : nativeCayleyRadialDir (0:P)=1 := by simp [nativeCayleyRadialDir]
  have h0 (s : ℝ) : 0≤nativeHoferOriginalArcContactDensity α (F.projection n) e s := by
    have H := actual_native_bishop_original_circle_contact_density F hr hα hX hJJ hPos n (0:P)
      (show (0:ℝ)<1 by norm_num)
    simpa only [hb0,e] using H.2.2.1 s
  have hφ := native_hofer_Cayley_angle_velocity_range hr (show (0:ℝ)<1 by norm_num) (1:ℂ)
  have hRange : φ '' (univ : Set ℝ)=Ioo 0 1 := by
    simpa only [Complex.arg_one,nativeHoferCayleyAngleOffset,zero_div,zero_add,φ] using hφ.2.2.2
  have hInt : Ioo (0:ℝ) 1⊆{t|0≤d t} := by
    intro t ht
    rw [←hRange] at ht
    obtain ⟨s,_,rfl⟩ := ht
    have hE := actual_native_Cayley_seam_contact_density_changes_by_positive_angle_velocity
      α (F.projection n) (F.isOpen_neighborhood n) (F.projection_smooth n) hr
      (show (0:ℝ)<1 by norm_num) (F.roundClosed_subset n) (1:ℂ) norm_one s
    have H := h0 s
    change 0≤nativeHoferOriginalArcContactDensity α (F.projection n)
      (nativeHoferOriginalCayleySeamArc r 1 1) s at H
    rw [hE] at H
    exact nonneg_of_mul_nonneg_right H ((hφ.2.2.1 s).1)
  have hd := (actual_native_fixed_angle_contact_density_continuous_periodic α hα (F.projection n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) r (F.roundClosed_subset n)).1
  have hClose : IsClosed {t|0≤d t} := isClosed_le continuous_const hd
  intro t ht
  have hc : t∈closure (Ioo (0:ℝ) 1) := by
    rwa [closure_Ioo (zero_ne_one : (0:ℝ)≠1)]
  exact closure_minimal hInt hClose hc

#print axioms actual_native_Cayley_seam_contact_density_changes_by_positive_angle_velocity
#print axioms actual_native_fixed_angle_contact_density_continuous_periodic
#print axioms actual_native_bishop_fixed_angle_contact_density_nonnegative
end CannasHarness.Smooth.Ch11HoferNativeBubble

