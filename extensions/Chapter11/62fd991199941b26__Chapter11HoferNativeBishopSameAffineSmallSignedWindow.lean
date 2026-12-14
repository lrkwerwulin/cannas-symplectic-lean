import CannasHarness.Chapter11HoferNativeBishopActualChartCoefficientSmooth
import CannasHarness.Chapter11HoferNativeBishopFarAffineOriginalEnergy

/-! A true smaller interior window on the same chosen affine
sequence. The same signed coefficient is smooth and uniformly
close to its one frozen value, and its first two target
derivatives have one common compact bound. No first-jet
compactness follows in this file. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E
local notation "IF" => 𝓘(ℝ,F)
local notation "O" => F→L[ℝ]F

structure NativeBishopActualSmallSignedCRWindow
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x)
    (α : Form E M 1) (X : SmoothVectorField E M) (J : M→E→L[ℝ]E) (η : ℝ) where
  domainRadius : ℝ
  targetRadius : ℝ
  coeffOneCap : ℝ
  coeffTwoCap : ℝ
  domain_pos : 0<domainRadius
  domain_inside : domainRadius<W.radius
  target_pos : 0<targetRadius
  coeffOne_nonneg : 0≤coeffOneCap
  coeffTwo_nonneg : 0≤coeffTwoCap
  target_actual : closedBall (0:F) targetRadius⊆
    ((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).target
  coefficient_smooth : ContDiffOn ℝ ∞ (nativeBishopActualChartCylindricalJ α X J W.chart)
    ((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).target
  center_square : ∀ v : F, let A := nativeBishopActualChartCylindricalJ α X J W.chart 0
    A (A v)=-v
  uniform_target_coeff : ∀ y∈closedBall (0:F) targetRadius,
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    ‖A y-A 0‖<η ∧ ‖fderiv ℝ A y‖≤coeffOneCap ∧
      ‖iteratedFDeriv ℝ 2 A y‖≤coeffTwoCap
  coordinate_C0 : TendstoUniformlyOn (fun n q=>W.chart (a n q,u n q))
    (fun q=>W.chart ((g q).1,W.v q)) atTop (closedBall x domainRadius)
  same_actual_rows :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
    let f := fun n q=>W.chart (a n q,u n q)
    ∀ᶠ n in atTop,closedBall x domainRadius⊆U n ∧
      (∀ q∈closedBall x domainRadius,(a n q,u n q)∈W.chart.source ∧
        f n q∈closedBall (0:F) (targetRadius/2)) ∧
      ContDiffOn ℝ ∞ (f n) (ball x domainRadius) ∧
      ∀ q∈ball x domainRadius,‖fderiv ℝ (f n) q‖≤‖D‖*4 ∧
        fderiv ℝ (f n) q domainT=A (f n q) (fderiv ℝ (f n) q domainS) ∧
        ‖A (f n q)-A 0‖<η

theorem actual_native_bishop_same_affine_uniform_small_signed_window
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x) (hg : Continuous g)
    (α : Form E M 1) (hα : α.IsSmooth) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J (W.v x)) (extChartAt IE (W.v x)).target)
    (hOrig : ∀ n,IsOpen (U n) ∧ ContMDiffOn IP IE ∞ (u n) (U n) ∧
      ContDiffOn ℝ ∞ (a n) (U n) ∧ ∀ q∈U n,CylindricalCRAt α X (J (u n q)) (u n) (a n) q)
    (hObs : ∀ n q,q∈U n→DifferentiableAt ℝ (fun z=>(a n z,j (u n z))) q ∧
      ‖fderiv ℝ (fun z=>(a n z,j (u n z))) q‖≤4)
    (η : ℝ) (hη : 0<η) :
    Nonempty (NativeBishopActualSmallSignedCRWindow (E:=E) W α X J η) := by
  let Q := W.chart
  let p := ((g x).1,W.v x)
  let T := (nativeHoferTargetExit (E:=E) p.2).trans Q
  let A := nativeBishopActualChartCylindricalJ α X J Q
  let v := fun n q=>Q (a n q,u n q)
  let v₀ := fun q=>Q ((g q).1,W.v q)
  have hp : p∈Q.source := W.anchor_source
  have hp₀ : Q p=0 := W.anchor_coordinate
  have hpInv : Q.symm (0:F)=p := hp₀ ▸ Q.left_inv hp
  have h0Q : (0:F)∈Q.target := hp₀ ▸ Q.map_source hp
  have h0T : (0:F)∈T.target := by
    refine ⟨h0Q,?_⟩
    change Q.symm (0:F)∈(nativeHoferTargetExit (E:=E) p.2).target
    rw [hpInv]
    exact ⟨mem_univ _,mem_extChartAt_source _⟩
  have hA : ContDiffOn ℝ ∞ A T.target :=
    actual_native_bishop_same_chart_J_smooth_on_true_transition_target α hα X J Q
      W.smooth_forward W.smooth_inverse p.2 hJs
  have hC : ContinuousAt A (0:F) := (hA.continuousOn 0 h0T).continuousAt (T.open_target.mem_nhds h0T)
  obtain ⟨s,hs,hsT⟩ := Metric.isOpen_iff.mp T.open_target 0 h0T
  obtain ⟨d,hd,hdA⟩ := Metric.continuousAt_iff.mp hC η hη
  let b := min s d/2
  have hb : 0<b := half_pos (lt_min hs hd)
  have hbs : b<s := (half_lt_self (lt_min hs hd)).trans_le (min_le_left _ _)
  have hbd : b<d := (half_lt_self (lt_min hs hd)).trans_le (min_le_right _ _)
  have hbT : closedBall (0:F) b⊆T.target := (closedBall_subset_ball hbs).trans hsT
  have hSmall (y : F) (hy : y∈closedBall (0:F) b) : ‖A y-A 0‖<η := by
    have h := hdA (closedBall_subset_ball hbd hy)
    simpa only [dist_eq_norm] using h
  have hD₁ : ContinuousOn (fun y : F=>‖fderiv ℝ A y‖) T.target := by
    have h := ContinuousOn.continuousOn_iteratedFDeriv (k:=1) hA T.open_target (by simp)
    have hn : ContinuousOn (fun y : F=>‖iteratedFDeriv ℝ 1 A y‖) T.target :=
      continuous_norm.comp_continuousOn h
    simpa only [norm_iteratedFDeriv_one] using hn
  have hD₂ : ContinuousOn (fun y : F=>‖iteratedFDeriv ℝ 2 A y‖) T.target :=
    continuous_norm.comp_continuousOn
      (ContinuousOn.continuousOn_iteratedFDeriv (k:=2) hA T.open_target
        (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)))
  obtain ⟨M₁,hM₁⟩ := (isCompact_closedBall (0:F) b).bddAbove_image (hD₁.mono hbT)
  obtain ⟨M₂,hM₂⟩ := (isCompact_closedBall (0:F) b).bddAbove_image (hD₂.mono hbT)
  have hBounds (y : F) (hy : y∈closedBall (0:F) b) :
      ‖A y-A 0‖<η ∧ ‖fderiv ℝ A y‖≤max 0 M₁ ∧ ‖iteratedFDeriv ℝ 2 A y‖≤max 0 M₂ :=
    ⟨hSmall y hy,(hM₁ (mem_image_of_mem _ hy)).trans (le_max_right _ _),
      (hM₂ (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  have hLift : ContinuousAt (fun q : P=>((g q).1,W.v q)) x :=
    (hg.fst.prodMk W.continuous_v).continuousAt
  have hV₀ : ContinuousAt v₀ x :=
    ContinuousAt.comp (f:=fun q : P=>((g q).1,W.v q))
      ((Q.continuousOn p hp).continuousAt (Q.open_source.mem_nhds hp)) hLift
  have hVx : v₀ x=0 := hp₀
  obtain ⟨t,ht,htV⟩ := Metric.continuousAt_iff.mp hV₀ (b/4) (by positivity)
  let ρ := min t W.radius/2
  have hMin : 0<min t W.radius := lt_min ht W.radius_pos
  have hρ : 0<ρ := half_pos hMin
  have hρt : ρ<t := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hρW : ρ<W.radius := (half_lt_self hMin).trans_le (min_le_right _ _)
  have hSub : closedBall x ρ⊆closedBall x W.radius := closedBall_subset_closedBall hρW.le
  have hSub' : ball x ρ⊆ball x W.radius := ball_subset_ball hρW.le
  have hC₀ : TendstoUniformlyOn v v₀ atTop (closedBall x ρ) := W.actual_coordinate_value_limit.mono hSub
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
  have hDer := W.actual_coordinate_derivative_cap 4 hObs
  refine ⟨⟨ρ,b,max 0 M₁,max 0 M₂,hρ,hρW,hb,le_max_left _ _,le_max_left _ _,hbT,hA,
    fun w=>native_bishop_actual_chart_cylindrical_J_square α X hX J hJ hJJ Q
      W.smooth_forward W.smooth_inverse 0 h0Q w,hBounds,hC₀,?_⟩⟩
  filter_upwards [W.same_true_windows,hDer,Metric.tendstoUniformlyOn_iff.mp hC₀ (b/4) (by positivity)] with n hn hd0 hCV
  have hU : closedBall x ρ⊆U n := hSub.trans hn.1
  have hQTarget (q : P) (hq : q∈closedBall x ρ) : v n q∈closedBall (0:F) (b/2) := by
    have hL := htV (closedBall_subset_ball hρt hq)
    rw [hVx] at hL
    have hN := hCV q hq
    rw [dist_comm] at hN
    have hT := dist_triangle (v n q) (v₀ q) (0:F)
    exact mem_closedBall.mpr (by linarith)
  have hMap : MapsTo (fun q=>(a n q,u n q)) (ball x ρ) Q.source :=
    fun q hq=>(hn.2 q (hSub (ball_subset_closedBall hq))).1
  obtain ⟨hUn,hu,ha,hcr⟩ := hOrig n
  have hIn : ball x ρ⊆U n := ball_subset_closedBall.trans hU
  have hSmooth : ContDiffOn ℝ ∞ (v n) (ball x ρ) :=
    (W.smooth_forward.comp ((ha.contMDiffOn.prodMk hu).mono hIn) hMap).contDiffOn
  refine ⟨hU,fun q hq=>⟨(hn.2 q (hSub hq)).1,hQTarget q hq⟩,hSmooth,?_⟩
  intro q hq
  have hqU : q∈U n := hIn hq
  have hu' := ((hu q hqU).contMDiffAt (hUn.mem_nhds hqU)).mdifferentiableAt (by simp)
  have ha' := ((ha q hqU).contDiffAt (hUn.mem_nhds hqU)).differentiableAt (by simp)
  have hP := actual_native_bishop_signed_CR_in_actual_projected_target α X hX J hJ
    Q W.smooth_forward W.smooth_inverse (u n) (a n) q hu' ha' (hMap hq)
  have hQb : v n q∈closedBall (0:F) b :=
    closedBall_subset_closedBall (half_lt_self hb).le (hQTarget q (ball_subset_closedBall hq))
  exact ⟨(hd0 q (hSub' hq)).2,hP.2.2.mp (hcr q hqU),hSmall _ hQb⟩

#print axioms actual_native_bishop_same_affine_uniform_small_signed_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
