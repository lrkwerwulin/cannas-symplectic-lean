import CannasHarness.CodexAIGCChapter30AuxiliaryChartMeasure

/-! Cannas da Silva §30.3, PDF 203 / printed 195, b015–017.
A full principal-fiber window in the actual native coupling strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge
  Ch30ReducedVolume Ch17TopFormLinearity

section Geometry
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))

/-- Actual owner window: pull the base/time window back by the given
principal trivialization and genuine chart on the reduced base, and retain
exactly the specified group coordinates. With `H = univ` this includes
every point of each supported principal fiber. -/
def principalFiberWindow (ε : ℝ) (y : B) (e₀ : OpenPartialHomeomorph Z (B × G))
    (A : Set (FB × ℝ)) (H : Set G) : Set (momentOpenStrip Z ε) :=
  {q | q.val.1 ∈ e₀.source ∧ (e₀ q.val.1).1 ∈ (chartAt FB y).source ∧
    ((chartAt FB y) (e₀ q.val.1).1, q.val.2) ∈ A ∧ (e₀ q.val.1).2 ∈ H}

omit [ChartedSpace EL Z] [CommGroup G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
theorem principalFiberWindow_full_measurable (ε : ℝ) (y : B)
    (e₀ : OpenPartialHomeomorph Z (B × G)) (A : Set (FB × ℝ)) (hA : MeasurableSet A)
    [MeasurableSpace (momentOpenStrip Z ε)] [BorelSpace (momentOpenStrip Z ε)] :
    MeasurableSet (principalFiberWindow ε y e₀ A univ) := by
  classical
  let U := momentOpenStrip Z ε
  let c := chartAt FB y
  let f : U → Z := fun q => q.val.1
  let g : U → B := fun q => (e₀ (f q)).1
  let t : U → ℝ := fun q => q.val.2
  let S := f ⁻¹' e₀.source
  let T := S ∩ g ⁻¹' c.source
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have ht : Continuous t := continuous_snd.comp continuous_subtype_val
  have hS : IsOpen S := e₀.open_source.preimage hf
  have hg : ContinuousOn g S :=
    continuous_fst.continuousOn.comp (e₀.continuousOn.comp hf.continuousOn (fun _ h => h))
      (fun _ _ => mem_univ _)
  have hT : IsOpen T := hg.isOpen_inter_preimage hS c.open_source
  let k : U → FB × ℝ := fun q => (c (g q), t q)
  have hk : ContinuousOn k T :=
    (c.continuousOn.comp (hg.mono inter_subset_left) inter_subset_right).prodMk ht.continuousOn
  let k' := T.piecewise k (fun _ => (0 : FB × ℝ))
  have hk' : Measurable k' :=
    hk.measurable_piecewise continuous_const.continuousOn hT.measurableSet
  have heq : principalFiberWindow ε y e₀ A univ = T ∩ k' ⁻¹' A := by
    ext q
    constructor
    · intro h
      have hq : q ∈ T := ⟨h.1,h.2.1⟩
      refine ⟨hq,?_⟩
      change k' q ∈ A
      rw [show k' q = k q from piecewise_eq_of_mem T k _ hq]
      exact h.2.2.1
    · rintro ⟨hq,hq'⟩
      change k' q ∈ A at hq'
      rw [show k' q = k q from piecewise_eq_of_mem T k _ hq] at hq'
      exact ⟨hq.1,hq.2,hq',mem_univ _⟩
  exact heq ▸ hT.measurableSet.inter (hk' hA)

omit [ChartedSpace EL Z] [CommGroup G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
/-- With all angular coordinates, the owner window is literally saturated
for the given quotient map. -/
theorem principalFiberWindow_full_eq_quotient (ε : ℝ) (y : B) (π : Z → B)
    (D : Set B) (e₀ : OpenPartialHomeomorph Z (B × G))
    (hs : e₀.source = π ⁻¹' D) (hp : ∀ z ∈ e₀.source, (e₀ z).1 = π z)
    (A : Set (FB × ℝ)) :
    principalFiberWindow ε y e₀ A univ =
      {q | π q.val.1 ∈ D ∧ π q.val.1 ∈ (chartAt FB y).source ∧
        ((chartAt FB y) (π q.val.1), q.val.2) ∈ A} := by
  ext q
  constructor
  · rintro ⟨h₀,hc,ha,_⟩
    have hd : q.val.1 ∈ π ⁻¹' D := hs ▸ h₀
    refine ⟨hd,?_⟩
    rw [← hp q.val.1 h₀]
    exact ⟨hc,ha⟩
  · rintro ⟨hd,hc,ha⟩
    have h₀ : q.val.1 ∈ e₀.source := by rw [hs]; exact hd
    refine ⟨h₀,?_⟩
    rw [hp q.val.1 h₀]
    exact ⟨hc,ha,mem_univ _⟩

omit [ChartedSpace EL Z] in
/-- The exact image in the owner trivialization of any supported angular
subset of an actual Euclidean branch. This identity is geometric, not a
measure hypothesis. -/
theorem principalFiberWindow_branch_image
    (ε : ℝ) (y : B) (p : PeriodOneCircleCoordinates G) (D : Set B)
    (e₀ : OpenPartialHomeomorph Z (B × G)) (ht : e₀.target = D ×ˢ (univ : Set G))
    (e : OpenPartialHomeomorph V (momentOpenStrip Z ε))
    (hpoint : EqOn ((Subtype.val : momentOpenStrip Z ε → Z × ℝ) ∘ e)
      (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source)
    (A : Set (FB × ℝ))
    (hA : A ⊆ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ
      {t : ℝ | |t| < ε}) (J : Set ℝ)
    (hwin : (principalAngleLastSplit m) ⁻¹' (A ×ˢ J) ⊆ e.source) :
    e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ J)) =
      principalFiberWindow ε y e₀ A (periodAngle p '' J) := by
  classical
  let c := chartAt FB y
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    let x := principalEuclideanLinearSplit m v
    have hv' : (x.1.1,x.2) ∈ A ∧ x.1.2 ∈ J := hv
    have hc := (hA hv'.1).1.1
    let b := c.symm x.1.1
    let g := periodAngle p x.1.2
    have hbg : (b,g) ∈ e₀.target := ht ▸ ⟨(hA hv'.1).1.2,mem_univ _⟩
    have hval : (e v).val = (e₀.symm (b,g),x.2) := hpoint (hwin hv)
    have hown := e₀.right_inv hbg
    show (e v).val.1 ∈ e₀.source ∧ (e₀ (e v).val.1).1 ∈ c.source ∧
      (c (e₀ (e v).val.1).1,(e v).val.2) ∈ A ∧ (e₀ (e v).val.1).2 ∈ periodAngle p '' J
    rw [hval]
    simp only [hown]
    exact ⟨e₀.map_target hbg,c.map_target hc,by simpa only [b,c.right_inv hc] using hv'.1,
      ⟨x.1.2,hv'.2,rfl⟩⟩
  · intro hq
    obtain ⟨h₀,hc,hqA,t,ht',hp⟩ := hq
    let b := (e₀ q.val.1).1
    let x : (FB × ℝ) × ℝ := ((c b,t),q.val.2)
    let v := (principalEuclideanLinearSplit m).symm x
    have hPx : principalEuclideanLinearSplit m v = x :=
      (principalEuclideanLinearSplit m).apply_symm_apply x
    have hv : v ∈ (principalAngleLastSplit m) ⁻¹' (A ×ˢ J) := by
      change (((principalEuclideanLinearSplit m v).1.1,(principalEuclideanLinearSplit m v).2) ∈ A) ∧
        (principalEuclideanLinearSplit m v).1.2 ∈ J
      rw [hPx]
      exact ⟨hqA,ht'⟩
    refine ⟨v,hv,Subtype.ext ?_⟩
    have hk := hpoint (hwin hv)
    change (e v).val = (e₀.symm (c.symm (principalEuclideanLinearSplit m v).1.1,
      periodAngle p (principalEuclideanLinearSplit m v).1.2),(principalEuclideanLinearSplit m v).2) at hk
    rw [hk,hPx]
    change (e₀.symm (c.symm (c b),periodAngle p t),q.val.2) = q.val
    rw [c.left_inv hc,hp]
    change (e₀.symm (e₀ q.val.1),q.val.2) = q.val
    rw [e₀.left_inv h₀]

private theorem fullWindow_period_images (p : PeriodOneCircleCoordinates G) :
    periodAngle p '' Ioo (0:ℝ) 1 = ({1} : Set G)ᶜ ∧
    periodAngle p '' ({0} : Set ℝ) = ({1} : Set G) := by
  refine ⟨(periodOne_bijOn_punctured p).image_eq,?_⟩
  rw [Set.image_singleton]
  change ({p.exponential 1} : Set G) = {1}
  rw [map_one]

omit [ChartedSpace EL Z] [CommGroup G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
theorem principalFiberWindow_punctured_union_cut [One G] (ε : ℝ) (y : B)
    (e₀ : OpenPartialHomeomorph Z (B × G)) (A : Set (FB × ℝ)) :
    principalFiberWindow ε y e₀ A univ =
      principalFiberWindow ε y e₀ A ({1}ᶜ) ∪ principalFiberWindow ε y e₀ A {1} ∧
    Disjoint (principalFiberWindow ε y e₀ A ({1}ᶜ)) (principalFiberWindow ε y e₀ A {1}) := by
  constructor
  · ext q
    simp only [principalFiberWindow,mem_setOf_eq,mem_union,mem_univ,and_true,mem_compl_iff]
    tauto
  · rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => h₁.2.2.2 h₂.2.2.2

end Geometry

section Measured
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local notation "IP" => (ModelWithCorners.prod IB IR)
local instance (priority := 10) fullPrincipalWindowCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance fullPrincipalWindowCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1600000 in
/-- The entire supported principal-fiber window for the fixed owner
trivialization is measurable and has exactly the reduced-coordinate mass.
The punctured turn and its null angular cut are disjoint subsets of this
actual full window. No measure comparison outside this trivialization is used. -/
theorem actualPrincipalStrip_full_window_measure
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {D : Set B} (hD : IsOpen D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (hS : e₀.source = R.quotient ⁻¹' D) (hE : e₀.target = D ×ˢ (univ : Set G))
    (he₀ : ContMDiffOn IL IP ∞ e₀ e₀.source)
    (he₀' : ContMDiffOn IP IL ∞ e₀.symm e₀.target)
    (hP : ∀ z ∈ e₀.source, (e₀ z).1 = R.quotient z)
    (hact : ∀ z ∈ e₀.source, ∀ g : G, (e₀ (R.action.action g z)).2 = g * (e₀ z).2)
    (y : B) (hy : y ∈ D) (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W)
      (A : Set (FB × ℝ)) (_hA : MeasurableSet A)
      (_hwin : A ⊆ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ
           {t : ℝ | |t| < ε}),
      MeasurableSet (principalFiberWindow ε y e₀ A univ) ∧
      η.measure (principalFiberWindow ε y e₀ A {1}) = 0 ∧
      η.measure (principalFiberWindow ε y e₀ A univ) =
        ∫⁻ u in A, ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
          Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun i => EuclideanSpace.single i 1)| ∂volume := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro mU bU scU W hW η A hA hwin
  let J := Ioo (0:ℝ) 1
  let J' := Ioo (-1/2:ℝ) (1/2)
  obtain ⟨e,heS,hepoint,heMass⟩ :=
    actualPrincipalStrip_turn_measure_full R α hα β hβ hD e₀ hS hE he₀ he₀' hP hact y hy p ε hε
      W hW η
  have hJ' : J' ∈ ({J,J'} : Set (Set ℝ)) := by simp
  obtain ⟨k,hkS,hkpoint,hkSmooth,hkInv⟩ :=
    actualPrincipalStrip_turn_and_cut ε hε y p D hy e₀ hE he₀ he₀' J' hJ'
  have heWin : (principalAngleLastSplit m) ⁻¹' (A ×ˢ J) ⊆ e.source := by
    intro v hv
    let x := principalEuclideanLinearSplit m v
    have hx : (x.1.1,x.2) ∈ A ∧ x.1.2 ∈ J := hv
    rw [heS]
    exact ⟨⟨(hwin hx.1).1,hx.2⟩,(hwin hx.1).2⟩
  have hkWin : (principalAngleLastSplit m) ⁻¹' (A ×ˢ ({0} : Set ℝ)) ⊆ k.source := by
    intro v hv
    let x := principalEuclideanLinearSplit m v
    have hx : (x.1.1,x.2) ∈ A ∧ x.1.2 ∈ ({0} : Set ℝ) := hv
    have h0 : x.1.2 = 0 := hx.2
    rw [hkS]
    exact ⟨⟨(hwin hx.1).1,by change x.1.2 ∈ J'; rw [h0]; constructor <;> norm_num [J']⟩,(hwin hx.1).2⟩
  obtain ⟨hTurn,hCut⟩ := fullWindow_period_images p
  have heImage := principalFiberWindow_branch_image ε y p D e₀ hE e hepoint A hwin J heWin
  have hkImage := principalFiberWindow_branch_image ε y p D e₀ hE k hkpoint A hwin {0} hkWin
  rw [show periodAngle p '' J = ({1} : Set G)ᶜ from hTurn] at heImage
  rw [hCut] at hkImage
  have hMass := heMass A hA heWin
  rw [heImage] at hMass
  have hNull := liouvilleMeasure_angularCut_full W η k hkSmooth hkInv volume
    (principalAngleLastSplit m) (principalAngleLastSplit_preserves_volume m) A hA 0 hkWin
  rw [hkImage] at hNull
  refine ⟨principalFiberWindow_full_measurable ε y e₀ A hA,hNull,?_⟩
  rw [(principalFiberWindow_punctured_union_cut ε y e₀ A).1]
  refine (le_antisymm ?_ (measure_mono subset_union_left)).trans hMass
  simpa only [hNull,add_zero] using (measure_union_le (μ := η.measure)
    (principalFiberWindow ε y e₀ A ({1}ᶜ)) (principalFiberWindow ε y e₀ A {1}))

end Measured

#print axioms principalFiberWindow_full_measurable
#print axioms principalFiberWindow_full_eq_quotient
#print axioms principalFiberWindow_branch_image
#print axioms principalFiberWindow_punctured_union_cut
#print axioms actualPrincipalStrip_full_window_measure
end CannasHarness.Smooth.Ch30LocalDHDensity
