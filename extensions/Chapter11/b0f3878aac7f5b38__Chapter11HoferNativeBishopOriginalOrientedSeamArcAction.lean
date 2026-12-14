import CannasHarness.Chapter11HoferNativeBishopActualReflectedUniformOriginalSlopes

/-! Actual oriented original seam arcs, not abstract test curves.
Increasing the boundary parameter is the positive quarter turn of
the true scaled outward normal. The contact density is the literal
pullback along the original disk projection restricted to this arc. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1310000
noncomputable section
open Set Filter Function Manifold Metric Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeHoferOriginalCayleySeamArc (r ρ : ℝ) (q : ℂ) (t : ℝ) : P :=
  nativeCayleyDiskChart r ρ q ((0,t):P)

private theorem native_bishop_real_seam_line_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ=>((0,s):P)) domainT t := by
  simpa [domainT] using (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)

theorem actual_native_bishop_original_Cayley_seam_arc_positive_orientation
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1) :
    let e := nativeHoferOriginalCayleySeamArc r ρ q
    Injective e ∧ MapsTo e univ (nativeRoundBoundary r) ∧
    (∀ t s : ℝ,dist (e t) (e s)≤(2*ρ)*dist t s) ∧
    ∀ t : ℝ,let fac := nativeHoferCayleySeamNormalFactor r ρ t
      0<fac ∧
      HasDerivAt e (fac • nativeHoferQuarterTurn (nativeHoferRoundOutwardUnit r (e t))) t := by
  let T := nativeCayleyDiskChart r ρ q
  let l := fun t : ℝ=>((0,t):P)
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let cap : NNReal := ⟨2*ρ,by positivity⟩
  have hB := native_cayley_cartesian_bijective_boundary hr hρ q hq
  have hD (t : ℝ) : (l t).1=0 := rfl
  have hR (t : ℝ) : e t∈nativeRoundBoundary r := (hB.mapsTo (hD t)).1
  have hC : LipschitzOnWith cap T nativeBishopClosedCayleyLeft :=
    native_bishop_closed_cayley_left_convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (fun z hz=>(native_cayley_left_hasFDerivAt hr hρ q z hz).differentiableAt)
      (fun z hz=>actual_native_hofer_Cayley_world_derivative_norm_le_scale hr hρ q hq z hz)
  refine ⟨?_,fun t _=>hR t,?_,?_⟩
  · intro t s he
    exact congrArg Prod.snd (hB.injOn (hD t) (hD s) he)
  · intro t s
    have hL : dist (l t) (l s)=dist t s := by simp [l,Prod.dist_eq]
    rw [←hL]
    exact hC.dist_le_mul (l t) (hD t).le (l s) (hD s).le
  · intro t
    let z := l t
    let fac := nativeHoferCayleySeamNormalFactor r ρ t
    let v := nativeHoferRoundOutwardUnit r (e t)
    have hF := native_cayley_left_hasFDerivAt hr hρ q z (hD t).le
    have hRot : fderiv ℝ T z domainT=nativeHoferQuarterTurn (fderiv ℝ T z domainS) := by
      rw [hF.fderiv]
      exact (native_cayley_prod_multiplier_columns _).2
    obtain ⟨_,_,_,hPos,_,hS⟩ := actual_native_Cayley_seam_first_axis_is_positive_outward_unit hr hρ q hq z (hD t)
    have hEq : fderiv ℝ T z domainT=fac • nativeHoferQuarterTurn v := by
      rw [hRot,hS]
      change nativeHoferQuarterTurn (fac • v)=fac • nativeHoferQuarterTurn v
      ext <;> simp [nativeHoferQuarterTurn,smul_eq_mul,mul_neg]
    have hA := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t (native_bishop_real_seam_line_hasDerivAt t)
    exact ⟨hPos,hEq ▸ hA⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHoferOriginalArcContactDensity
    (α : Form E M 1) (u : P→M) (e : ℝ→P) (t : ℝ) : ℝ :=
  Form.eval₁ α (u (e t)) (mfderiv IR IE (u∘e) t (1:ℝ))

def nativeHoferOriginalArcContactAction
    (α : Form E M 1) (u : P→M) (e : ℝ→P) (ε : ℝ) : ℝ :=
  ∫ t in -ε..ε,nativeHoferOriginalArcContactDensity α u e t

theorem actual_native_bishop_original_arc_density_is_scaled_height_slope
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    {r : ℝ} {ι : P→M} {K : Set P}
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (n : ℕ) (b : P) (ρ : ℝ) (hρ : 0<ρ) (height : ℝ) :
    let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
    let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
    let a := fun z=>F.height n (T z)-(F.boundaryHeight n-height)
    let s := fun t : ℝ=>fderiv ℝ a ((0,t):P) domainS
    Continuous s ∧ nativeHoferOriginalArcContactDensity α (F.projection n) e=s := by
  let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
  let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
  let a := fun z=>F.height n (T z)-(F.boundaryHeight n-height)
  let u := F.projection n∘T
  let l := fun t : ℝ=>((0,t):P)
  let s := fun t=>fderiv ℝ a (l t) domainS
  have hl : Continuous l := continuous_const.prodMk continuous_id
  have hL := actual_native_cayley_chart_interior_CR α X hX J hJJ (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) hr hρ
    (nativeCayleyRadialDir b) (native_cayley_radial_dir_unit b)
    (F.boundaryHeight n-height) (F.roundClosed_subset n) (F.disk_CR n)
  have hAt (t : ℝ) : (ContDiffAt ℝ ∞ a (l t)) ∧
      mfderiv IR IE (F.projection n∘e) t (1:ℝ)=mfderiv IP IE u (l t) domainT ∧
      s t=Form.eval₁ α (u (l t)) (mfderiv IP IE u (l t) domainT) := by
    let z := l t
    obtain ⟨V,hV,hz,hu,ha,_⟩ := actual_native_bishop_Cayley_smooth_across_true_seam_without_target_chart
      F hr (fun _=>b) (fun _=>ρ) (fun _=>hρ) height n z rfl
    have ha' : ContDiffAt ℝ ∞ a z := (ha z hz).contDiffAt (hV.mem_nhds hz)
    have hu' : MDifferentiableAt IP IE u z :=
      ((hu z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
    have hd₁ := (hu'.hasMFDerivAt.comp t (native_bishop_real_seam_line_hasDerivAt t).hasFDerivAt.hasMFDerivAt).mfderiv
    have hd₂ := DFunLike.congr_fun hd₁ (1:ℝ)
    change mfderiv IR IE (F.projection n∘e) t (1:ℝ)=
      mfderiv IP IE u z ((ContinuousLinearMap.toSpanSingleton ℝ domainT) (1:ℝ)) at hd₂
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hd₂
    have hs := native_hofer_signed_real_s_limit_from_actual_open_left α hα u a hV hu ha z hz rfl
      (fun w _ hw=>(hL w hw).real_s)
    exact ⟨ha',hd₂,hs⟩
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro t
    have hc : ContinuousAt (fun z=>fderiv ℝ a z domainS) (l t) :=
      ((hAt t).1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact hc.comp hl.continuousAt
  · funext t
    change Form.eval₁ α (u (l t)) (mfderiv IR IE (F.projection n∘e) t (1:ℝ))=s t
    rw [(hAt t).2.1]
    exact (hAt t).2.2.symm

#print axioms actual_native_bishop_original_Cayley_seam_arc_positive_orientation
#print axioms actual_native_bishop_original_arc_density_is_scaled_height_slope
end CannasHarness.Smooth.Ch11HoferNativeBubble
