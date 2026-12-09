import CannasHarness.CodexAIGCChapter30CylinderFactorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Cannas da Silva, §30.3, author PDF 203 / printed 195, b015–017:
the actual normalized native form is the orbit integrand wedge moment time. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Module Equiv
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17WedgeCombinatorics
  Ch17CoordinateWedge Ch30ReducedVolume Ch17TopFormLinearity

section FormIdentity
variable {D M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]

omit [IsManifold 𝓘(ℝ,D) ∞ M] in
private theorem power_evaluation {n : ℕ} (b : Basis (Fin n) ℝ D)
    (w : SmoothForms (E := D) (M := M) 2) (z : M) (step : ℕ) :
    fiberWedgePower b (w.1 z) step = (smoothTwoFormPower b w step).1 z := by
  induction step with
  | zero => rfl
  | succ step ih =>
    rw [fiberWedgePower,smoothTwoFormPower,ih]
    rfl

end FormIdentity

section Actual
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}

local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "L" => ContinuousLinearMap.fst ℝ EL ℝ
local notation "T" => ContinuousLinearMap.snd ℝ EL ℝ

local instance (priority := 10) actualCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ

private def frame' (n : ℕ) : Basis (Fin n) ℝ (RealCoordinates n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

omit [IsManifold 𝓘(ℝ,EL) ∞ Z] in
private theorem mixed_is_wedge {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ))
    (α : Form EL Z 1) (z : Z) (x : ℝ) :
    cylinderMixedFactor α (z,x) =
      wedgeCAM b ((α z).compContinuousLinearMap L) (degreeOne T) := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EL) (F := ℝ) (0 : Fin 1)
  let K := ((C.symm (α z)).comp L).prod T
  change (wedgeCAM (Basis.finTwoProd ℝ)
      (degreeOne (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ))).compContinuousLinearMap K = _
  rw [cylinder_wedge_pullback b (Basis.finTwoProd ℝ)]
  have ha : (degreeOne (ContinuousLinearMap.fst ℝ ℝ ℝ)).compContinuousLinearMap K =
      (α z).compContinuousLinearMap L := by
    calc
      _ = (C (C.symm (α z))).compContinuousLinearMap L := by
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      _ = _ := by rw [C.apply_symm_apply]
  have hb : (degreeOne (ContinuousLinearMap.snd ℝ ℝ ℝ)).compContinuousLinearMap K = degreeOne T := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [ha,hb]

private theorem orbitAssoc {n k : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ))
    (S : AlternatingFiber (EL × ℝ) k) (a d : AlternatingFiber (EL × ℝ) 1) :
    wedgeCAM b S (wedgeCAM b a d) = wedgeCAM b (wedgeCAM b S a) d := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact (wedgeCAM_assoc_apply b S a d v).symm

set_option maxHeartbeats 300000 in
private theorem reducedPower_pullback
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FL) (M := B) 2)
    {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ)) (z : Z) (x : ℝ) :
    fiberWedgePower b (cylinderReducedFactor R.quotient R.reduced β.1 (z,x)) m =
      (Form.pullback (E := EL) R.quotient (affineBaseTopForm R β x) z).compContinuousLinearMap L := by
  let U : EL →L[ℝ] FL := mfderiv 𝓘(ℝ,EL) 𝓘(ℝ,FL) R.quotient z
  let Q := U.comp L
  let om : SmoothForms (E := FL) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  let A : AlternatingFiber FL 2 := (om - x • β).1 (R.quotient z)
  let S : AlternatingFiber FL (2*m) := (smoothTwoFormPower (frame' (2*m)) (om - x • β) m).1 (R.quotient z)
  change fiberWedgePower b (A.compContinuousLinearMap Q) m =
    (S.compContinuousLinearMap U).compContinuousLinearMap L
  have H := cylinder_fiberWedgePower_pullback b (frame' (2*m)) Q A m
  have hP : fiberWedgePower (frame' (2*m)) A m = S :=
    power_evaluation (frame' (2*m)) (om - x • β) (R.quotient z) m
  exact H.trans (congrArg (fun f : AlternatingFiber FL (2*m) => f.compContinuousLinearMap Q) hP)

set_option maxHeartbeats 300000 in
/-- The normalized actual cylinder wedge is precisely the actual source
orbitTopForm pulled back from the level, wedged on the right with dx. -/
theorem couplingForm_normalized_orbitTopForm
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : α.IsSmooth)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Basis (Fin n) ℝ (EL × ℝ)) (z : Z) (x : ℝ) :
    ((↑(m+1).factorial : ℝ)⁻¹) •
      fiberWedgePower b (couplingForm R.quotient R.reduced α (z,x)) (m+1) =
    ((↑m.factorial : ℝ)⁻¹) •
      wedgeCAM b ((orbitTopForm R α β x z).compContinuousLinearMap L) (degreeOne T) := by
  let S : AlternatingFiber EL (2*m) :=
    Form.pullback (E := EL) R.quotient (affineBaseTopForm R β x) z
  let P : AlternatingFiber (EL × ℝ) (2*m) :=
    fiberWedgePower b (cylinderReducedFactor R.quotient R.reduced β.1 (z,x)) m
  let C : AlternatingFiber (EL × ℝ) 2 := cylinderMixedFactor α (z,x)
  let g : AlternatingFiber (EL × ℝ) 1 := (α z).compContinuousLinearMap L
  let d : AlternatingFiber (EL × ℝ) 1 := degreeOne T
  have hP : P = S.compContinuousLinearMap L := reducedPower_pullback R β b z x
  have hC : C = wedgeCAM b g d := mixed_is_wedge b α z x
  have hO : (orbitTopForm R α β x z).compContinuousLinearMap L =
      wedgeCAM b (S.compContinuousLinearMap L) g :=
    cylinder_wedge_pullback b (frame' (2*m+1)) L S (α z)
  have hW : wedgeCAM b P C =
      wedgeCAM b ((orbitTopForm R α β x z).compContinuousLinearMap L) d :=
    (congrArg₂ (wedgeCAM b) hP hC).trans
      ((orbitAssoc b (S.compContinuousLinearMap L) g d).trans
        (congrArg (fun u : AlternatingFiber (EL × ℝ) (2*m+1) => wedgeCAM b u d) hO.symm))
  have hm : Module.finrank ℝ FL = 2*m := by simp
  have hn := couplingForm_normalized_wedge b (frame' (2*m)) R.quotient
    R.principal.projection_smooth R.reduced α hα β.1 hβ (z,x) m hm
  exact hn.trans (congrArg (fun f : AlternatingFiber (EL × ℝ) (2*(m+1)) =>
    ((↑m.factorial : ℝ)⁻¹) • f) hW)

end Actual


section ActualPeriod
open MeasureTheory
variable {E F Z B G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]

local notation "IZ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def periodOneOrbit (period : PeriodOneCircleCoordinates G) (ψ : SmoothAction ℝ G E Z)
    (z : Z) (t : ℝ) : Z := ψ.action (period.exponential (Multiplicative.ofAdd t)) z

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem periodOneOrbit_smooth (period : PeriodOneCircleCoordinates G)
    (ψ : SmoothAction ℝ G E Z) (z : Z) : ContMDiff IR IZ ∞ (periodOneOrbit period ψ z) :=
  ψ.smooth.comp (period.smooth.prodMk contMDiff_const)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem periodOneOrbit_derivative (period : PeriodOneCircleCoordinates G)
    (ψ : SmoothAction ℝ G E Z) (z : Z) (t : ℝ) :
    (mfderiv IR IZ (periodOneOrbit period ψ z) t : ℝ →L[ℝ] E) (1:ℝ) =
      ψ.fundamental (1:ℝ) (periodOneOrbit period ψ z t) := by
  let q := periodOneOrbit period ψ z t
  let a : G → Z := fun g => ψ.action g q
  let e := fun u : ℝ => period.exponential (Multiplicative.ofAdd u)
  let f := fun u : ℝ => u + t
  have he0 : e 0 = 1 := period.exponential.map_one
  have ha : ContMDiff IR IZ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hfs : ContDiff ℝ ∞ f := contDiff_id.add contDiff_const
  have hs : ContMDiffAt IR IR ∞ f 0 := hfs.contDiffAt.contMDiffAt
  have hf : f 0 = t := zero_add _
  have hf' : (fderiv ℝ f 0) (1:ℝ) = 1 := by simp [f, fderiv_add_const]
  have heq : periodOneOrbit period ψ z ∘ f = a ∘ e := by
    funext u
    change ψ.action (period.exponential (Multiplicative.ofAdd (u+t))) z =
      ψ.action (period.exponential (Multiplicative.ofAdd u))
        (ψ.action (period.exponential (Multiplicative.ofAdd t)) z)
    rw [← ψ.mul,← map_mul]
    rfl
  have H := mfderiv_comp (0:ℝ)
    ((periodOneOrbit_smooth period ψ z).mdifferentiableAt (by simp) (x := f 0))
    (hs.mdifferentiableAt (by simp))
  have K := mfderiv_comp (0:ℝ)
    (ha.mdifferentiableAt (by simp) (x := e 0))
    (period.smooth.mdifferentiableAt (by simp) (x := (0:ℝ)))
  change mfderiv IR IZ (a ∘ e) 0 = _ at K
  rw [heq,mfderiv_eq_fderiv,hf] at H
  have HK : mfderiv IR IZ (a ∘ e) 0 = _ := K
  rw [he0] at HK
  rw [HK] at H
  have HH := DFunLike.congr_fun H (1:ℝ)
  change (mfderiv IR IZ a (1:G)) ((mfderiv IR IR e 0 : ℝ →L[ℝ] ℝ) (1:ℝ)) =
      (mfderiv IR IZ (periodOneOrbit period ψ z) t) ((fderiv ℝ f 0) (1:ℝ)) at HH
  rw [period.derivative_one,hf'] at HH
  exact HH.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- On an actual equivariant local principal-product chart, the exponent
has literal angle coordinate exp(t) times the initial circle coordinate.
The pullback connection has coefficient 1 at *every* such t. -/
theorem principalChart_periodOne_connection (period : PeriodOneCircleCoordinates G)
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hp : IsPrincipalBundle (F := F) ψ π)
    (α : Form E Z 1) (hα : IsNormalizedCircleConnection ψ α) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ e : OpenPartialHomeomorph Z (B × G), e.source = π ⁻¹' U ∧
      e.target = U ×ˢ (univ : Set G) ∧ ∀ z ∈ e.source, ∀ t : ℝ,
      e.symm (π z, period.exponential (Multiplicative.ofAdd t) * (e z).2) =
        periodOneOrbit period ψ z t ∧
      Form.eval₁ α (periodOneOrbit period ψ z t)
        ((mfderiv IR IZ (periodOneOrbit period ψ z) t : ℝ →L[ℝ] E) (1:ℝ)) = 1 := by
  obtain ⟨U,hU,hb,e,hes,het,_,_,hproj,hact⟩ := hp.locally_trivial b
  refine ⟨U,hU,hb,e,hes,het,?_⟩
  intro z hz t
  let g := period.exponential (Multiplicative.ofAdd t)
  have hinv : π (ψ.action g z) = π z := by
    have hg : ψ.action g z ∈ ψ.orbit z := ⟨g,rfl⟩
    rw [← hp.fibers z] at hg
    exact hg
  have hmem : ψ.action g z ∈ e.source := by
    rw [hes] at hz ⊢
    exact show π (ψ.action g z) ∈ U by rwa [hinv]
  have he : e (ψ.action g z) = (π z,g * (e z).2) :=
    Prod.ext ((hproj _ hmem).trans hinv) (hact z hz g)
  refine ⟨?_,?_⟩
  · change e.symm (π z,g * (e z).2) = ψ.action g z
    rw [← he,e.left_inv hmem]
  · rw [periodOneOrbit_derivative]
    exact hα.2.2 _

def radianOrbit (period : PeriodOneCircleCoordinates G) (ψ : SmoothAction ℝ G E Z)
    (z : Z) (θ : ℝ) : Z := periodOneOrbit period ψ z (θ / (2 * Real.pi))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- Radian angle traverses the same actual period-one orbit at speed
1/(2π), so the connection coefficient is exactly 1/(2π), not 1. -/
theorem radianOrbit_connection (period : PeriodOneCircleCoordinates G)
    (ψ : SmoothAction ℝ G E Z) (α : Form E Z 1)
    (hα : IsNormalizedCircleConnection ψ α) (z : Z) (θ : ℝ) :
    Form.eval₁ α (radianOrbit period ψ z θ)
      ((mfderiv IR IZ (radianOrbit period ψ z) θ : ℝ →L[ℝ] E) (1:ℝ)) =
      (2 * Real.pi)⁻¹ := by
  let f := fun x : ℝ => (2 * Real.pi)⁻¹ * x
  have hf : HasDerivAt f (2 * Real.pi)⁻¹ θ := by
    simpa [f] using (hasDerivAt_id θ).const_mul (2 * Real.pi)⁻¹
  have he : radianOrbit period ψ z = periodOneOrbit period ψ z ∘ f := by
    funext x
    change periodOneOrbit period ψ z (x / (2 * Real.pi)) = periodOneOrbit period ψ z (f x)
    congr 1
    dsimp [f]
    rw [div_eq_mul_inv,mul_comm]
  have H := mfderiv_comp θ
    ((periodOneOrbit_smooth period ψ z).mdifferentiableAt (by simp) (x := f θ))
    hf.differentiableAt.mdifferentiableAt
  rw [← he,mfderiv_eq_fderiv,hf.hasFDerivAt.fderiv] at H
  have hd := DFunLike.congr_fun H (1:ℝ)
  let D : ℝ →L[ℝ] E := mfderiv IR IZ (periodOneOrbit period ψ z) (f θ)
  change _ = D ((ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)⁻¹) (1:ℝ)) at hd
  rw [ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hd
  have hv : D ((2 * Real.pi)⁻¹) = (2 * Real.pi)⁻¹ • D 1 := by
    conv_lhs => rw [show (2 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ • (1:ℝ) by simp]
    rw [map_smul]
  let D0 : ℝ →L[ℝ] E := mfderiv IR IZ (radianOrbit period ψ z) θ
  have hD0 : D0 (1:ℝ) = D (2 * Real.pi)⁻¹ := hd
  change Form.eval₁ α (radianOrbit period ψ z θ) (D0 1) = _
  rw [hD0,hv]
  have hpow : D (1:ℝ) = ψ.fundamental (1:ℝ) (periodOneOrbit period ψ z (f θ)) :=
    periodOneOrbit_derivative period ψ z (f θ)
  rw [hpow]
  have hq : radianOrbit period ψ z θ = periodOneOrbit period ψ z (f θ) := congrFun he θ
  change Form.eval₁ α _ _ = _
  rw [hq]
  unfold Form.eval₁
  let q := periodOneOrbit period ψ z (f θ)
  let v : E := ψ.fundamental (1:ℝ) q
  let r := (2 * Real.pi)⁻¹
  have hu : Function.update (![v] : Fin 1 → E) 0 (r • v) = ![r • v] := by
    funext i
    fin_cases i
    simp
  have H' := (α q).toContinuousMultilinearMap.map_update_smul ![v] 0 r v
  have hu0 : Function.update (![v] : Fin 1 → E) 0 v = ![v] := by
    funext i
    fin_cases i
    simp
  rw [hu,hu0] at H'
  change (α q) ![r • v] = r * (α q) ![v] at H'
  change (α q) ![r • v] = _
  rw [H']
  change (2 * Real.pi)⁻¹ * Form.eval₁ α q v = _
  rw [hα.2.2,mul_one]


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- The integral of the actual connection coefficient on one turn is one
in both conventions, with distinct derivatives and interval lengths. -/
theorem orbitConnection_one_turn_integrals (period : PeriodOneCircleCoordinates G)
    (ψ : SmoothAction ℝ G E Z) (α : Form E Z 1)
    (hα : IsNormalizedCircleConnection ψ α) (z : Z) :
    (∫ t in (0:ℝ)..1, Form.eval₁ α (periodOneOrbit period ψ z t)
      ((mfderiv IR IZ (periodOneOrbit period ψ z) t : ℝ →L[ℝ] E) (1:ℝ))) = 1 ∧
    (∫ θ in (0:ℝ)..(2*Real.pi), Form.eval₁ α (radianOrbit period ψ z θ)
      ((mfderiv IR IZ (radianOrbit period ψ z) θ : ℝ →L[ℝ] E) (1:ℝ))) = 1 := by
  constructor
  · have H (t : ℝ) :
        Form.eval₁ α (periodOneOrbit period ψ z t)
          ((mfderiv IR IZ (periodOneOrbit period ψ z) t : ℝ →L[ℝ] E) (1:ℝ)) = 1 := by
      rw [periodOneOrbit_derivative]
      exact hα.2.2 _
    simp_rw [H]
    norm_num [intervalIntegral.integral_const]
  · simp_rw [radianOrbit_connection period ψ α hα z]
    rw [intervalIntegral.integral_const]
    change (2 * Real.pi - 0) * (2 * Real.pi)⁻¹ = 1
    rw [sub_zero,mul_inv_cancel₀ (by positivity)]

end ActualPeriod

#print axioms couplingForm_normalized_orbitTopForm
#print axioms periodOneOrbit_derivative
#print axioms principalChart_periodOne_connection
#print axioms radianOrbit_connection
#print axioms orbitConnection_one_turn_integrals
end CannasHarness.Smooth.Ch30LocalDHDensity
