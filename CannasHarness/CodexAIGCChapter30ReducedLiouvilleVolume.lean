import CannasHarness.CodexAIGCChapter30ModelTimeDensity
import CannasHarness.CodexAIGCChapter30CircleCurvatureClosure

/-! Cannas da Silva §30.3, PDF 203 / printed 195, b015–017.
The actual local model density and native reduced Liouville total mass.
No ambient transport or comparison with the oriented compact integral. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero Ch17HodgeCovector Ch17IntegratedAdjoint Ch17TopFormLinearity
  Ch30ReducedVolume

section Affine
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "IL" => 𝓘(ℝ,EL)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IR" => 𝓘(ℝ,ℝ)

local instance (priority := 10) reducedVolumeCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ

private def reducedVolumeFrame (m : ℕ) : Basis (Fin (2*m)) ℝ (ReducedModel m) :=
  (EuclideanSpace.basisFun _ _).toBasis

/-- At a supported time, nondegeneracy of the actual coupled form
implies nondegeneracy downstairs: lift a radical vector horizontally. -/
theorem affineReducedForm_nondegenerate_of_coupling
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (t : ℝ)
    (hN : ∀ z : Z, ∀ u : EL × ℝ,
      (∀ v : EL × ℝ, Form.eval₂ (couplingForm R.quotient R.reduced α) (z,t) u v = 0) →
        u = 0) :
    (R.reduced.form - t • β.1).IsNondegenerate := by
  intro b u hu
  obtain ⟨c,hc⟩ := Ch30Chern.principalChart_cover (F := FB) R.principal b
  let z := c.section b
  have hπz : R.quotient z = b := c.section_project hc
  let D : EL →L[ℝ] FB := mfderiv IL IB R.quotient z
  obtain ⟨v₀,hv₀⟩ := principalProjection_derivative_surjective R.action R.quotient R.principal z u
  let v : EL := v₀
  have hv : D v = u := hv₀
  let o : EL := R.action.fundamental (1:ℝ) z
  let k : ℝ := Form.eval₁ α z v
  let v' : EL := v - k • o
  have hD₀ : D o = 0 := principalProjection_fundamental_zero R.action R.quotient R.principal z
  have hAo : Form.eval₁ α z o = 1 := hα.2.2 z
  have hD : D v' = u := by
    change D (v - k • o) = u
    rw [map_sub,map_smul,hD₀,smul_zero,sub_zero]
    exact hv
  let Q := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EL) (F := ℝ) (0 : Fin 1)
  let f : EL →L[ℝ] ℝ := Q.symm (α z)
  have hf (a : EL) : f a = Form.eval₁ α z a := by
    have h := congrArg (fun A : AlternatingFiber EL 1 => A ![a]) (Q.apply_symm_apply (α z))
    change f a = Form.eval₁ α z a at h
    exact h
  have ha : Form.eval₁ α z v' = 0 := by
    rw [← hf v']
    change f (v - k • o) = 0
    rw [map_sub,map_smul,hf v,hf o,hAo,smul_eq_mul,mul_one]
    exact sub_self k
  have hzero : (v',0) = (0 : EL × ℝ) := by
    apply hN z (v',0)
    intro q
    rw [couplingForm_eval_split R.quotient R.principal.projection_smooth R.reduced α hα.1 β.1 hβ]
    change Form.eval₂ (R.reduced.form - t • β.1) (R.quotient z) (D v') (D q.1) +
      Form.eval₁ α z v' * q.2 - Form.eval₁ α z q.1 * 0 = 0
    rw [hπz,hD,hu (D q.1),ha,zero_mul,mul_zero,zero_add,sub_zero]
  have hv₀ : v' = 0 := congrArg Prod.fst hzero
  exact hD.symm.trans (by rw [hv₀,map_zero])

/-- The actual affine curvature slice is bundled downstairs, not
postulated as an already measured or identified reduced form. -/
theorem exists_affineReducedSymplecticForm_of_coupling
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (t : ℝ)
    (hN : ∀ z : Z, ∀ u : EL × ℝ,
      (∀ v : EL × ℝ, Form.eval₂ (couplingForm R.quotient R.reduced α) (z,t) u v = 0) →
        u = 0) :
    ∃ Wt : SymplecticForm FB B, Wt.form = R.reduced.form - t • β.1 := by
  classical
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  let σ : SmoothForms (E := FB) (M := B) 2 := om - t • β
  choose C hC using Ch30Chern.principalChart_cover (F := FB) R.principal
  have hbD := Ch30Chern.principalConnection_curvature_closed_of_cover R.principal C
    (fun x => ⟨x,hC x⟩) α hα.1 β.1 hβ.symm
  have hb := isClosed_of_native_exteriorDerivative_zero β.1 β.2 (fun x => congrFun hbD x)
  have hc : σ.1.IsClosed := by
    intro p y hy
    have hU := (chartAt FB p).open_target.uniqueDiffWithinAt (𝕜 := ℝ) hy
    have Hsub : Form.inChart σ.1 p =
        Form.inChart R.reduced.form p - t • Form.inChart β.1 p := by
      funext x
      ext v
      rfl
    have H : Form.inChart σ.1 p =
        Form.inChart R.reduced.form p + (-t) • Form.inChart β.1 p := by
      rw [Hsub]
      funext x
      ext v
      change (Form.inChart R.reduced.form p x) v - t * (Form.inChart β.1 p x) v =
        (Form.inChart R.reduced.form p x) v + (-t) * (Form.inChart β.1 p x) v
      ring
    have h₁ := (R.reduced.isSymplectic.1 p).differentiableOn (by simp) y hy
    have h₂ := ((β.2 p).const_smul (-t)).differentiableOn (by simp) y hy
    change DifferentiableWithinAt ℝ ((-t) • Form.inChart β.1 p) (chartAt FB p).target y at h₂
    rw [H,extDerivWithin_add hU h₁ h₂,extDerivWithin_smul (-t) _ hU,
      R.reduced.isSymplectic.2.1 p y hy,hb p y hy]
    simp
  refine ⟨⟨σ.1,σ.2,hc,?_⟩,rfl⟩
  exact affineReducedForm_nondegenerate_of_coupling R α hα β hβ t hN

omit [IsManifold 𝓘(ℝ,FB) ∞ B] in
private theorem reducedPower_eval {n : ℕ} (b : Basis (Fin n) ℝ FB)
    (A : SmoothForms (E := FB) (M := B) 2) (y : B) (k : ℕ) :
    fiberWedgePower b (A.1 y) k = (smoothTwoFormPower b A k).1 y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fiberWedgePower,smoothTwoFormPower,ih]
    rfl

omit [IsManifold 𝓘(ℝ,FB) ∞ B] in
private theorem reducedPower_inChart (b : Basis (Fin (2*m)) ℝ FB)
    (A : SmoothForms (E := FB) (M := B) 2) (y : B) (x : FB) :
    fiberWedgePower b (Form.inChart A.1 y x) m =
      Form.inChart (smoothTwoFormPower b A m).1 y x := by
  unfold Form.inChart Form.pullback
  rw [cylinder_fiberWedgePower_pullback b b,reducedPower_eval]

variable [MeasurableSpace B] [BorelSpace B]

omit [MeasurableSpace B] [BorelSpace B] in
/-- The V418 coefficient on a true reduced native chart is the ordinary
Liouville chart density of the actual affine slice, numerically normalized. -/
theorem extendedOwnerCoefficient_eq_affineLiouvilleDensity
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (t : ℝ)
    (Wt : SymplecticForm FB B) (hform : Wt.form = R.reduced.form - t • β.1)
    (y : B) (x : FB) (hx : x ∈ (chartAt FB y).target) :
    extendedModelReducedOwnerCoefficient R β y (x,t) =
      ENNReal.ofReal (liouvilleDensity (n := m) Wt y x) := by
  let c := chartAt FB y
  let b := reducedVolumeFrame m
  have hc : c.symm.MDifferentiable IB IB := by
    have h₁ : ContMDiffOn IB IB ∞ c.symm c.target := contMDiffOn_chart_symm
    have h₂ : ContMDiffOn IB IB ∞ c c.source := contMDiffOn_chart
    exact ⟨h₁.mdifferentiableOn (by simp),h₂.mdifferentiableOn (by simp)⟩
  have hN := actualAdditionalChartDensity_eq_abs_normalized Wt c.symm hc x hx
  have hFrame : (b : Fin (2*m) → FB) = fun j => EuclideanSpace.single j 1 := by
    funext j
    simp [b,reducedVolumeFrame]
  have hNative : additionalChartLiouvilleDensity Wt c.symm x = liouvilleDensity (n := m) Wt y x := by
    let A : AlternatingFiber FB 2 := Form.inChart Wt.form y x
    let K : Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
      fun i j => A ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]
    have hK : nativeDensitySkew b A = K := by
      ext i j
      simp [K,nativeDensitySkew,b,reducedVolumeFrame]
    change Real.sqrt (nativeDensitySkew b A).det = Real.sqrt K.det
    rw [hK]
  let σ : SmoothForms (E := FB) (M := B) 2 :=
    (⟨R.reduced.form,R.reduced.isSymplectic.1⟩ : SmoothForms (E := FB) (M := B) 2) - t • β
  have hσ : (⟨Wt.form,Wt.isSymplectic.1⟩ : SmoothForms (E := FB) (M := B) 2) = σ :=
    Subtype.ext hform
  have hTop : fiberWedgePower b (Form.inChart Wt.form y x) m =
      Form.inChart (affineBaseTopForm R β t) y x := by
    have h := reducedPower_inChart b ⟨Wt.form,Wt.isSymplectic.1⟩ y x
    have he := congrArg (fun A : SmoothForms (E := FB) (M := B) 2 =>
      Form.inChart (smoothTwoFormPower b A m).1 y x) hσ
    exact h.trans he
  rw [extendedModelReducedOwnerCoefficient_eq_of_mem R β y (x,t) hx,← hNative,hN]
  unfold modelReducedOwnerCoefficient nativeSignedTopCoefficient
  change ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) * _| =
    ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) * fiberWedgePower b (Form.inChart Wt.form y x) m b|
  rw [hTop,hFrame]

/-- Summing the actual reduced measure on V417's disjoint owner
pieces identifies the V418 marginal sum. No volume equality is a premise. -/
theorem modelOwnerMarginalSum_eq_reducedLiouvilleMass
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (t : ℝ)
    (Wt : SymplecticForm FB B) (hform : Wt.form = R.reduced.form - t • β.1)
    (η : LiouvilleMeasure (n := m) Wt) (C : ℕ → PrincipalCylinderOwner R.action R.quotient)
    (hCover : (⋃ i, (C i).basePatch) = univ) :
    (∑' i, ∫⁻ x in (chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i),
      extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume) =
      η.measure univ := by
  let O (i : ℕ) := (C i).basePatch
  let K := disjointed O
  have hKm : ∀ i, MeasurableSet (K i) := MeasurableSet.disjointed
    (fun i => (C i).open_basePatch.measurableSet)
  have hK : (⋃ i, K i) = univ := by
    change (⋃ i, disjointed O i) = univ
    rw [iUnion_disjointed]
    exact hCover
  have hc (i : ℕ) : K i ⊆ (chartAt FB (C i).center).source :=
    fun _ hz => ((disjointed_subset O i) hz).2
  have hPiece (i : ℕ) : (∫⁻ x in (chartAt FB (C i).center) '' K i,
      extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume) =
        η.measure (K i) := by
    let y := (C i).center
    let c := chartAt FB y
    let A : Set FB := c '' K i
    have hA : MeasurableSet A := chartImage_measurable (m := m) y (hKm i) (hc i)
    have hAt : A ⊆ c.target := by
      rintro _ ⟨z,hz,rfl⟩
      exact c.map_source (hc i hz)
    have hImg : c.symm '' A = K i := by
      ext z
      constructor
      · rintro ⟨x,⟨u,hu,rfl⟩,rfl⟩
        rwa [c.left_inv (hc i hu)]
      · intro hz
        exact ⟨c z,⟨z,hz,rfl⟩,c.left_inv (hc i hz)⟩
    have hM := η.local_density y A hA hAt
    change η.measure (c.symm '' A) = _ at hM
    rw [hImg] at hM
    refine (setLIntegral_congr_fun hA ?_).trans hM.symm
    intro x hx
    exact extendedOwnerCoefficient_eq_affineLiouvilleDensity R β t Wt hform y x (hAt hx)
  change (∑' i, ∫⁻ x in (chartAt FB (C i).center) '' K i,
    extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume) = _
  rw [tsum_congr hPiece,← measure_iUnion (disjoint_disjointed O) hKm,hK]

end Affine

section Model
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CompactSpace B] [Nonempty B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local instance (priority := 10) reducedMassCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance reducedMassCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1800000 in
/-- Every pointwise value of the measurable V418 model density on its
supported open time interval is the total native Liouville mass of its
actual affine reduced slice. No ambient identification is used. -/
theorem actualModelCylinder_density_eq_reducedLiouvilleMass
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    letI : MeasurableSpace B := borel B
    letI : BorelSpace B := ⟨rfl⟩
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ C : ℕ → PrincipalCylinderOwner R.action R.quotient,
        (⋃ i, (C i).basePatch) = univ ∧
        let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i,
          ∫⁻ x in (chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i),
            extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume
        Measurable ρ ∧
        Measure.map (cylinderTime (Z := Z) ε) η.measure =
          ((volume : Measure ℝ).restrict {t : ℝ | |t| < ε}).withDensity ρ ∧
        ∀ t : ℝ, |t| < ε →
          ∃ Wt : SymplecticForm FB B, Wt.form = R.reduced.form - t • β.1 ∧
            Nonempty (LiouvilleMeasure (n := m) Wt) ∧
              ∀ μt : LiouvilleMeasure (n := m) Wt, ρ t = μt.measure univ := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact FB B
  intro mU bU scU W hW η
  obtain ⟨C,hC,hm,hρ⟩ := actualModelCylinder_time_map_withDensity R α hα β hβ p ε hε W hW η
  refine ⟨C,hC,hm,hρ,?_⟩
  intro t ht
  have hN (z : Z) (v : EL × ℝ)
      (hv : ∀ u : EL × ℝ, Form.eval₂ (couplingForm R.quotient R.reduced α) (z,t) v u = 0) :
      v = 0 := by
    let q : U := ⟨(z,t),ht⟩
    have hz : L v = 0 := by
      apply W.isSymplectic.2.2 q (L v)
      intro a
      change (W.form q) ![L v,a] = 0
      rw [hW q]
      change (couplingForm R.quotient R.reduced α (z,t)) (L.symm ∘ ![L v,a]) = 0
      have hpair : (L.symm : V → EL × ℝ) ∘ ![L v,a] = ![v,L.symm a] := by
        funext i
        fin_cases i
        · exact L.symm_apply_apply v
        · rfl
      rw [hpair]
      exact hv (L.symm a)
    exact L.injective (hz.trans L.map_zero.symm)
  obtain ⟨Wt,htForm⟩ := exists_affineReducedSymplecticForm_of_coupling R α hα β hβ t hN
  refine ⟨Wt,htForm,liouvilleMeasure_exists_secondCountable Wt,?_⟩
  intro μt
  exact modelOwnerMarginalSum_eq_reducedLiouvilleMass R β t Wt htForm μt C hC

end Model

#print axioms affineReducedForm_nondegenerate_of_coupling
#print axioms exists_affineReducedSymplecticForm_of_coupling
#print axioms extendedOwnerCoefficient_eq_affineLiouvilleDensity
#print axioms modelOwnerMarginalSum_eq_reducedLiouvilleMass
#print axioms actualModelCylinder_density_eq_reducedLiouvilleMass
end CannasHarness.Smooth.Ch30LocalDHDensity
