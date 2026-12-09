import CannasHarness.CodexAIGCChapter30PrincipalSmoothAngle

/-! Cannas da Silva §30.3, physical203 / printed195, b015–017.
The actual derivative columns of the principal chart. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17WedgeCombinatorics
  Ch17CoordinateWedge Ch30ReducedVolume Ch17TopFormLinearity

section Actual
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "IL" => 𝓘(ℝ,EL)
local notation "IB" => 𝓘(ℝ,FL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (𝓘(ℝ,FL).prod 𝓘(ℝ,ℝ))
local notation "IT" => (𝓘(ℝ,EL).prod 𝓘(ℝ,ℝ))
local notation "IQ" => ((𝓘(ℝ,FL).prod 𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℝ))

def principalPeriodLift (e : OpenPartialHomeomorph Z (B × G))
    (y : B) (p : PeriodOneCircleCoordinates G) (v : FL × ℝ) : Z :=
  e.symm ((chartAt FL y).symm v.1,periodAngle p v.2)

def principalPeriodTimeLift (e : OpenPartialHomeomorph Z (B × G))
    (y : B) (p : PeriodOneCircleCoordinates G) : ((FL × ℝ) × ℝ) → Z × ℝ :=
  Prod.map (principalPeriodLift (m := m) e y p) id

def principalWindowRows (m : ℕ) : Fin (2*(m+1)) → (ReducedModel m × ℝ) × ℝ :=
  let u : Fin (2*m+1) → (ReducedModel m × ℝ) :=
    Fin.snoc (fun j : Fin (2*m) => (EuclideanSpace.single j 1,0)) (0,1)
  Fin.snoc (fun i => (u i,0)) (0,1)

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] [CommGroup G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
private theorem principalLift_projection
    (π : Z → B)
    {U : Set B} (e : OpenPartialHomeomorph Z (B × G))
    (hE : e.target = U ×ˢ (univ : Set G))
    (hP : ∀ z ∈ e.source, (e z).1 = π z)
    (b : B) (hb : b ∈ U) (g : G) :
    π (e.symm (b,g)) = b := by
  have hv : (b,g) ∈ e.target := hE ▸ ⟨hb,mem_univ _⟩
  exact (hP _ (e.map_target hv)).symm.trans (congrArg Prod.fst (e.right_inv hv))

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] [IsManifold 𝓘(ℝ,FL) ∞ B] in
/-- Exact orbit identity in the native principal chart, not just at the
center of the angular coordinate. -/
theorem principalLift_orbit
    (ψ₀ : SmoothAction ℝ G EL Z) (π : Z → B) (P : IsPrincipalBundle (F := FL) ψ₀ π)
    {U : Set B} (e : OpenPartialHomeomorph Z (B × G))
    (hS : e.source = π ⁻¹' U) (hE : e.target = U ×ˢ (univ : Set G))
    (hP : ∀ z ∈ e.source, (e z).1 = π z)
    (hA : ∀ z ∈ e.source, ∀ g : G, (e (ψ₀.action g z)).2 = g * (e z).2)
    (b : B) (hb : b ∈ U) (p : PeriodOneCircleCoordinates G) :
    (fun t : ℝ => e.symm (b,periodAngle p t)) = periodOneOrbit p ψ₀ (e.symm (b,1)) := by
  funext t
  let z := e.symm (b,(1:G))
  let g := periodAngle p t
  have hmem : (b,(1:G)) ∈ e.target := hE ▸ ⟨hb,mem_univ _⟩
  have hz : z ∈ e.source := e.map_target hmem
  have hEZ : e z = (b,(1:G)) := e.right_inv hmem
  have hZ : π z = b := principalLift_projection π e hE hP b hb 1
  have hO : ψ₀.action g z ∈ ψ₀.orbit z := ⟨g,rfl⟩
  rw [← P.fibers z] at hO
  have hπ : π (ψ₀.action g z) = b := (show π (ψ₀.action g z) = π z from hO).trans hZ
  have hsrc : ψ₀.action g z ∈ e.source := hS ▸ (show π (ψ₀.action g z) ∈ U by rwa [hπ])
  have hEE : e (ψ₀.action g z) = (b,g) := by
    apply Prod.ext
    · exact (hP _ hsrc).trans hπ
    · simpa only [hEZ,Prod.snd,mul_one] using hA z hz g
  change e.symm (b,g) = ψ₀.action g z
  rw [← hEE,e.left_inv hsrc]

set_option maxHeartbeats 550000 in
omit [IsManifold 𝓘(ℝ,EL) ∞ Z] in
/-- Actual derivative column identities before applying the signed top form.
The reduced projection carries the base columns to the derivative of the
native reduced chart inverse, and the angular column is the true
fundamental vector at every angle. -/
theorem principalLift_derivative_columns
    (ψ₀ : SmoothAction ℝ G EL Z) (π : Z → B) (P : IsPrincipalBundle (F := FL) ψ₀ π)
    {U : Set B} (hU : IsOpen U) (e : OpenPartialHomeomorph Z (B × G))
    (hS : e.source = π ⁻¹' U) (hE : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn IP IL ∞ e.symm e.target)
    (hP : ∀ z ∈ e.source, (e z).1 = π z)
    (hA : ∀ z ∈ e.source, ∀ g : G, (e (ψ₀.action g z)).2 = g * (e z).2)
    (y : B) (p : PeriodOneCircleCoordinates G) (v : FL × ℝ)
    (hv : v.1 ∈ (chartAt FL y).target) (hu : (chartAt FL y).symm v.1 ∈ U) :
    let F := principalPeriodLift (m := m) e y p
    let D : (FL × ℝ) →L[ℝ] EL := mfderiv IP IL F v
    let Q : EL →L[ℝ] FL := mfderiv IL IB π (F v)
    MDifferentiableAt IP IL F v ∧
    (∀ u : FL, Q (D (u,0)) =
      (mfderiv IB IB (chartAt FL y).symm v.1 : FL →L[ℝ] FL) u) ∧
    D (0,1) = ψ₀.fundamental (1:ℝ) (F v) := by
  let c := (chartAt FL y).symm
  let F := principalPeriodLift (m := m) e y p
  let h := Prod.map c (periodAngle p)
  let D : (FL × ℝ) →L[ℝ] EL := mfderiv IP IL F v
  let Q : EL →L[ℝ] FL := mfderiv IL IB π (F v)
  have hc : ContMDiffAt IB IB ∞ c v.1 :=
    (contMDiffOn_chart_symm (I := IB) (x := y)).contMDiffAt ((chartAt FL y).open_target.mem_nhds hv)
  have hAng : ContMDiff IR IR ∞ (periodAngle p) := p.smooth
  have hh : ContMDiffAt IP IP ∞ h v := hc.prodMap' (hAng v.2)
  have hmem : h v ∈ e.target := hE ▸ ⟨hu,mem_univ _⟩
  have hF : ContMDiffAt IP IL ∞ F v :=
    (he.contMDiffAt (e.open_target.mem_nhds hmem)).comp v hh
  have hmd := hF.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  refine ⟨hmd,?_,?_⟩
  · have hne : ∀ᶠ v' in 𝓝 v, c v'.1 ∈ U :=
      ((hc.continuousAt.comp continuous_fst.continuousAt).tendsto) (hU.mem_nhds hu)
    have hEq : π ∘ F =ᶠ[𝓝 v] c ∘ Prod.fst := by
      filter_upwards [hne] with v' hv'
      exact principalLift_projection π e hE hP (c v'.1) hv' _
    have hD₁ := mfderiv_comp v
      (P.projection_smooth.mdifferentiableAt (by simp) (x := F v)) hmd
    have hmdc := hc.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hD₂ := mfderiv_comp v hmdc (mdifferentiableAt_fst (I := IB) (I' := IR))
    rw [hEq.mfderiv_eq,hD₂,mfderiv_fst] at hD₁
    intro u
    exact DFunLike.congr_fun hD₁.symm (u,0)
  · let k : ℝ → FL × ℝ := fun t => (v.1,t)
    have hk : MDifferentiableAt IR IP k v.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hk' : (mfderiv IR IP k v.2 : ℝ →L[ℝ] (FL × ℝ)) (1:ℝ) = (0,1) := by
      rw [mfderiv_prod_right]
      rfl
    have hD₃ := mfderiv_comp v.2 (show MDifferentiableAt IP IL F (k v.2) from hmd) hk
    have hO : F ∘ k = periodOneOrbit p ψ₀ (e.symm (c v.1,1)) :=
      principalLift_orbit ψ₀ π P e hS hE hP hA (c v.1) hu p
    rw [hO] at hD₃
    have hEval := DFunLike.congr_fun hD₃ (1:ℝ)
    change (mfderiv IR IL (periodOneOrbit p ψ₀ (e.symm (c v.1,1))) v.2 : ℝ →L[ℝ] EL) (1:ℝ) =
      D ((mfderiv IR IP k v.2 : ℝ →L[ℝ] (FL × ℝ)) (1:ℝ)) at hEval
    rw [hk',periodOneOrbit_derivative,← hO] at hEval
    exact hEval.symm

set_option maxHeartbeats 600000 in
/-- Evaluation on the derivative of the actual period-one principal/time
parameterization is independent of angle at every base-chart coordinate,
not just at the chart center. This is still a pointwise coefficient,
before comparing model Lebesgue measures. -/
theorem principalTimeLift_coupling_coefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (EL × ℝ))
    {U : Set B} (hU : IsOpen U) (e : OpenPartialHomeomorph Z (B × G))
    (hS : e.source = R.quotient ⁻¹' U) (hE : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn IP IL ∞ e.symm e.target)
    (hP : ∀ z ∈ e.source, (e z).1 = R.quotient z)
    (hA : ∀ z ∈ e.source, ∀ g : G, (e (R.action.action g z)).2 = g * (e z).2)
    (y : B) (p : PeriodOneCircleCoordinates G) (v : FL × ℝ) (x : ℝ)
    (hv : v.1 ∈ (chartAt FL y).target) (hu : (chartAt FL y).symm v.1 ∈ U) :
    let F := principalPeriodLift (m := m) e y p
    let T := principalPeriodTimeLift (m := m) e y p
    let DT : ((FL × ℝ) × ℝ) →L[ℝ] (EL × ℝ) := mfderiv IQ IT T (v,x)
    (((↑(m+1).factorial : ℝ)⁻¹) •
      fiberWedgePower b (couplingForm R.quotient R.reduced α (F v,x)) (m+1))
      (DT ∘ principalWindowRows m) =
    ((↑m.factorial : ℝ)⁻¹) * Form.inChart (affineBaseTopForm R β x) y v.1
      (fun i => EuclideanSpace.single i 1) := by
  let F := principalPeriodLift (m := m) e y p
  let T := principalPeriodTimeLift (m := m) e y p
  let D : (FL × ℝ) →L[ℝ] EL := mfderiv IP IL F v
  let DT : ((FL × ℝ) × ℝ) →L[ℝ] (EL × ℝ) := mfderiv IQ IT T (v,x)
  let a : Fin (2*m) → EL := fun i => D (EuclideanSpace.single i 1,0)
  let o : EL := D (0,1)
  obtain ⟨hmd,hbase,horbit⟩ := principalLift_derivative_columns R.action R.quotient R.principal
    hU e hS hE he hP hA y p v hv hu
  change D (0,1) = _ at horbit
  have hT : DT = D.prodMap (ContinuousLinearMap.id ℝ ℝ) := by
    change mfderiv IQ IT (Prod.map F id) (v,x) = _
    rw [mfderiv_prodMap hmd (mdifferentiableAt_id (I := IR)),mfderiv_id]
    rfl
  have hrows : DT ∘ principalWindowRows m = principalTimeRows a o := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [hT,principalWindowRows,principalTimeRows]
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [hT,principalWindowRows,principalTimeRows,o]
      · simp [hT,principalWindowRows,principalTimeRows,a]
  have hNorth : (mfderiv IL IB R.quotient (F v) : EL →L[ℝ] FL) o = 0 := by
    change (mfderiv IL IB R.quotient (F v) : EL →L[ℝ] FL) (D (0,1)) = 0
    rw [horbit]
    exact principalProjection_fundamental_zero R.action R.quotient R.principal _
  have hConnection : Form.eval₁ α (F v) o = 1 := by
    change Form.eval₁ α (F v) (D (0,1)) = 1
    rw [horbit,hα.2.2]
  have hQ : R.quotient (F v) = (chartAt FL y).symm v.1 :=
    principalLift_projection R.quotient e hE hP _ hu _
  change (((↑(m+1).factorial : ℝ)⁻¹) •
    fiberWedgePower b (couplingForm R.quotient R.reduced α (F v,x)) (m+1))
    (DT ∘ principalWindowRows m) = _
  rw [hrows,couplingForm_native_velocity_coefficient R α hα.1 β hβ b (F v) x a o hNorth,
    hConnection,mul_one]
  have hTuple : ((mfderiv IL IB R.quotient (F v) : EL →L[ℝ] FL) ∘ a) =
      ((mfderiv IB IB (chartAt FL y).symm v.1 : FL →L[ℝ] FL) ∘
        fun i : Fin (2*m) => EuclideanSpace.single i 1) := by
    funext i
    exact hbase (EuclideanSpace.single i 1)
  exact congrArg₂ (fun (q : B) (u : Fin (2*m) → FL) =>
    ((↑m.factorial : ℝ)⁻¹) * (affineBaseTopForm R β x q) u) hQ hTuple

end Actual
#print axioms principalLift_orbit
#print axioms principalLift_derivative_columns
#print axioms principalTimeLift_coupling_coefficient
end CannasHarness.Smooth.Ch30LocalDHDensity
