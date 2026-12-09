import CannasHarness.CodexAIGCChapter30MeasuredPrincipalWindow

/-! Cannas da Silva §30.3, PDF203 / printed195, b015–017.
Actual principal coordinates restricted to the native open moment strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero

section OpenRestriction
variable {P Q M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace M] [ChartedSpace P M]
local notation "IP" => 𝓘(ℝ,P)
local notation "IQ" => 𝓘(ℝ,Q)

/-- The reverse identity between the native and the postcomposed charted
spaces is genuinely smooth as well. -/
theorem linearRechart_id_forward (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    ContMDiff IP IQ ∞ (id : M → M) := by
  letI := linearRechart (M := M) L
  intro x
  let c := chartAt P x
  let d := chartAt Q x
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  have hE : d = c.trans l := rfl
  have hx : x ∈ c.source := mem_chart_source P x
  have hcx : c x ∈ c.target := c.map_source hx
  have hlocal : (d ∘ c.symm) =ᶠ[𝓝 (c x)] L := by
    filter_upwards [c.open_target.mem_nhds hcx] with q hq
    change d (c.symm q) = L q
    rw [hE]
    change L (c (c.symm q)) = L q
    rw [c.right_inv hq]
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  change ContDiffWithinAt ℝ ∞ (d ∘ c.symm) (range (IP : P → P)) (c x)
  exact (L.contDiff.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt

/-- Inverting the genuine open-submanifold inclusion is smooth on its
actual open image. -/
theorem opens_subtype_inverse_smooth (U : Opens M) (hU : Nonempty U) :
    ContMDiffOn IP IP ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm (U : Set M) := by
  let j := U.openPartialHomeomorphSubtypeCoe hU
  intro x hx
  let q : U := ⟨x,hx⟩
  have hi : (fun y : U => j.symm y.val) = id := by
    funext y
    exact j.left_inv (by simp [j])
  have h : ContMDiffAt IP IP ∞ (fun y : U => j.symm y.val) q := by
    rw [hi]
    exact contMDiffAt_id
  exact ((contMDiffAt_subtype_iff (U := U) (x := q) (f := j.symm)).mp h).contMDiffWithinAt

end OpenRestriction

section SplitSmooth
variable {m : ℕ}
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IQ" => (ModelWithCorners.prod (ModelWithCorners.prod IB IR) IR)

theorem principalEuclideanSplit_smooth :
    ContMDiff IV IQ ∞ (principalEuclideanLinearSplit m) := by
  let S := (principalEuclideanLinearSplit m).toContinuousLinearMap
  let A := (ContinuousLinearMap.fst ℝ FB ℝ).comp ((ContinuousLinearMap.fst ℝ (FB × ℝ) ℝ).comp S)
  let B := (ContinuousLinearMap.snd ℝ FB ℝ).comp ((ContinuousLinearMap.fst ℝ (FB × ℝ) ℝ).comp S)
  let T := (ContinuousLinearMap.snd ℝ (FB × ℝ) ℝ).comp S
  exact ((A.contDiff.contMDiff).prodMk (B.contDiff.contMDiff)).prodMk (T.contDiff.contMDiff)

theorem principalEuclideanSplit_inverse_smooth :
    ContMDiff IQ IV ∞ (principalEuclideanLinearSplit m).symm := by
  let S := (principalEuclideanLinearSplit m).symm.toContinuousLinearMap
  let A := S.comp ((ContinuousLinearMap.inl ℝ (FB × ℝ) ℝ).comp (ContinuousLinearMap.inl ℝ FB ℝ))
  let B := S.comp ((ContinuousLinearMap.inl ℝ (FB × ℝ) ℝ).comp (ContinuousLinearMap.inr ℝ FB ℝ))
  let T := S.comp (ContinuousLinearMap.inr ℝ (FB × ℝ) ℝ)
  have hA : ContMDiff IQ IV ∞ (fun q : ((FB × ℝ) × ℝ) => A q.1.1) :=
    A.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
  have hB : ContMDiff IQ IV ∞ (fun q : ((FB × ℝ) × ℝ) => B q.1.2) :=
    B.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)
  have hT : ContMDiff IQ IV ∞ (fun q : ((FB × ℝ) × ℝ) => T q.2) :=
    T.contDiff.contMDiff.comp contMDiff_snd
  have hL : (fun q : ((FB × ℝ) × ℝ) => A q.1.1 + B q.1.2 + T q.2) =
      (principalEuclideanLinearSplit m).symm := by
    funext q
    change S ((q.1.1,0),0) + S ((0,q.1.2),0) + S (0,q.2) = S q
    rw [← map_add,← map_add]
    congr 1
    ext <;> simp
  rw [← hL]
  exact (hA.add hB).add hT

end SplitSmooth
section StripTransport
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (LevelModel m) Z]
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IQ" => (ModelWithCorners.prod (ModelWithCorners.prod IB IR) IR)
local instance (priority := 10) narrowStripNativeCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ

/-- Restrict the actual product coordinate chart to the genuine open
strip and rechart in the standard Euclidean model, in both directions. -/
theorem restrictPrincipalChart_to_euclideanStrip (ε : ℝ)
    (hne : Nonempty (momentOpenStrip Z ε))
    (k : OpenPartialHomeomorph ((FB × ℝ) × ℝ) (Z × ℝ))
    (hk : ContMDiffOn IQ IT ∞ k k.source)
    (hk' : ContMDiffOn IT IQ ∞ k.symm k.target) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∃ e : OpenPartialHomeomorph V U,
      e.source = (principalEuclideanLinearSplit m) ⁻¹' (k.source ∩ k ⁻¹' (U : Set (Z × ℝ))) ∧
      EqOn ((Subtype.val : U → Z × ℝ) ∘ e) (k ∘ principalEuclideanLinearSplit m) e.source ∧
      ContMDiffOn IV IV ∞ e e.source ∧ ContMDiffOn IV IV ∞ e.symm e.target := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  let S := principalEuclideanLinearSplit m
  let l := S.toHomeomorph.toOpenPartialHomeomorph
  let j := U.openPartialHomeomorphSubtypeCoe hne
  let r := k.trans j.symm
  let e := l.trans r
  have hjT : j.target = (U : Set (Z × ℝ)) := Opens.openPartialHomeomorphSubtypeCoe_target _ _
  have hls : l.source = univ := rfl
  have hlT : l.target = univ := rfl
  have hrs : r.source = k.source ∩ k ⁻¹' (U : Set (Z × ℝ)) := by
    rw [show r = k.trans j.symm from rfl,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,hjT]
  have hes : e.source = S ⁻¹' (k.source ∩ k ⁻¹' (U : Set (Z × ℝ))) := by
    rw [show e = l.trans r from rfl,OpenPartialHomeomorph.trans_source,hls,univ_inter,hrs]
    rfl
  have hpt : EqOn ((Subtype.val : U → Z × ℝ) ∘ e) (k ∘ S) e.source := by
    intro y hy
    have h : k (S y) ∈ j.target := by
      rw [hes] at hy
      exact hjT ▸ hy.2
    change j (j.symm (k (S y))) = k (S y)
    exact j.right_inv h
  have hrf : ContMDiffOn IQ IT ∞ r r.source := by
    have hMaps : MapsTo k r.source (U : Set (Z × ℝ)) := by
      rw [hrs]
      exact inter_subset_right
    exact (opens_subtype_inverse_smooth U hne).comp
      (hk.mono (hrs ▸ inter_subset_left)) hMaps
  have hri : ContMDiffOn IT IQ ∞ r.symm r.target := by
    have hMaps : MapsTo (Subtype.val : U → Z × ℝ) r.target k.target := by
      intro z hz
      change z ∈ j.source ∧ j z ∈ k.target at hz
      exact hz.2
    exact hk'.comp contMDiff_subtype_val.contMDiffOn hMaps
  have hef : ContMDiffOn IV IT ∞ e e.source :=
    hrf.comp principalEuclideanSplit_smooth.contMDiffOn (fun _ hy => hy.2)
  have hei : ContMDiffOn IT IV ∞ e.symm e.target :=
    principalEuclideanSplit_inverse_smooth.comp_contMDiffOn
      (hri.mono (fun _ hz => hz.1))
  refine ⟨e,hes,hpt,?_,?_⟩
  · exact (linearRechart_id_forward L).comp_contMDiffOn hef
  · exact hei.comp (fun z _ => (linearRechart_id_derivative L z).1.contMDiffWithinAt)
      (mapsTo_id _)

end StripTransport

section PrincipalBranches
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IQ" => (ModelWithCorners.prod (ModelWithCorners.prod IB IR) IR)
local instance (priority := 10) branchNativeCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ

/-- With the actual trivialization fixed, either genuine angular branch
yields an actual Euclidean auxiliary chart into the open moment strip.
The exact support and pointwise projection to the original cylinder are
part of the conclusion. -/
theorem actualPrincipalStripChart_of_branch
    (ε : ℝ) (hε : 0 < ε) (y : B) (p : PeriodOneCircleCoordinates G)
    (D : Set B) (_hy : y ∈ D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (ht : e₀.target = D ×ˢ (univ : Set G))
    (he : ContMDiffOn IL (ModelWithCorners.prod IB IR) ∞ e₀ e₀.source)
    (he' : ContMDiffOn (ModelWithCorners.prod IB IR) IL ∞ e₀.symm e₀.target)
    (a : OpenPartialHomeomorph ℝ G)
    (ha : ContMDiffOn IR IR ∞ a a.source) (ha' : ContMDiffOn IR IR ∞ a.symm a.target)
    (hp : (a : ℝ → G) = periodAngle p) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∃ e : OpenPartialHomeomorph V U,
      e.source = (principalEuclideanLinearSplit m) ⁻¹'
        ((((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ a.source) ×ˢ {x : ℝ | |x| < ε}) ∧
      EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
        (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source ∧
      ContMDiffOn IV IV ∞ e e.source ∧ ContMDiffOn IV IV ∞ e.symm e.target := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  let c := (chartAt FB y).symm.prod a
  let d := c.trans e₀.symm
  let k := d.prod (OpenPartialHomeomorph.refl ℝ)
  have hne : Nonempty U :=
    ⟨⟨(e₀.symm (y,1),0),by change |(0:ℝ)| < ε; simpa only [abs_zero] using hε⟩⟩
  have hc : ContMDiffOn (ModelWithCorners.prod IB IR) (ModelWithCorners.prod IB IR) ∞ c c.source :=
    (contMDiffOn_chart_symm (I := IB) (x := y)).prodMap ha
  have hc' : ContMDiffOn (ModelWithCorners.prod IB IR) (ModelWithCorners.prod IB IR) ∞ c.symm c.target :=
    (contMDiffOn_chart (I := IB) (x := y)).prodMap ha'
  have hd : ContMDiffOn (ModelWithCorners.prod IB IR) IL ∞ d d.source :=
    he'.comp (hc.mono inter_subset_left) inter_subset_right
  have hd' : ContMDiffOn IL (ModelWithCorners.prod IB IR) ∞ d.symm d.target :=
    hc'.comp (he.mono inter_subset_left) inter_subset_right
  have hk : ContMDiffOn IQ IT ∞ k k.source := by
    rw [modelWithCornersSelf_prod]
    exact hd.prodMap contMDiff_id.contMDiffOn
  have hk' : ContMDiffOn IT IQ ∞ k.symm k.target := by
    rw [modelWithCornersSelf_prod]
    exact hd'.prodMap contMDiff_id.contMDiffOn
  obtain ⟨e,hes,hpt,hf,hi⟩ := restrictPrincipalChart_to_euclideanStrip (m := m) ε hne k hk hk'
  have hs : k.source ∩ k ⁻¹' (U : Set (Z × ℝ)) =
      ((((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ a.source) ×ˢ {x : ℝ | |x| < ε}) := by
    ext z
    have h : d.source = c.source ∩ c ⁻¹' e₀.target := rfl
    change (z.1 ∈ d.source ∧ z.2 ∈ (univ : Set ℝ)) ∧ |z.2| < ε ↔ _
    rw [h,ht]
    change (((z.1.1 ∈ (chartAt FB y).target ∧ z.1.2 ∈ a.source) ∧
      ((chartAt FB y).symm z.1.1 ∈ D ∧ a z.1.2 ∈ (univ : Set G))) ∧
      z.2 ∈ (univ : Set ℝ)) ∧ |z.2| < ε ↔ _
    simp only [mem_univ,and_true,mem_prod,mem_inter_iff,mem_preimage,mem_setOf_eq]
    tauto
  refine ⟨e,hes.trans (congrArg (fun s => (principalEuclideanLinearSplit m) ⁻¹' s) hs),?_,hf,hi⟩
  intro q hq
  refine (hpt hq).trans ?_
  let v := principalEuclideanLinearSplit m q
  change (e₀.symm ((chartAt FB y).symm v.1.1,a v.1.2),v.2) =
      (e₀.symm ((chartAt FB y).symm v.1.1,periodAngle p v.1.2),v.2)
  rw [show a v.1.2 = periodAngle p v.1.2 from congrFun hp _]

/-- The same true principal trivialization gives both the actual open turn
and a chart through its omitted angular cut. -/
theorem actualPrincipalStrip_turn_and_cut
    (ε : ℝ) (hε : 0 < ε) (y : B) (p : PeriodOneCircleCoordinates G)
    (D : Set B) (hy : y ∈ D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (ht : e₀.target = D ×ˢ (univ : Set G))
    (he : ContMDiffOn IL (ModelWithCorners.prod IB IR) ∞ e₀ e₀.source)
    (he' : ContMDiffOn (ModelWithCorners.prod IB IR) IL ∞ e₀.symm e₀.target) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∀ J ∈ ({Ioo (0:ℝ) 1,Ioo (-1/2:ℝ) (1/2)} : Set (Set ℝ)),
      ∃ e : OpenPartialHomeomorph V U,
        e.source = (principalEuclideanLinearSplit m) ⁻¹'
          ((((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ J) ×ˢ {x : ℝ | |x| < ε}) ∧
        EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
          (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source ∧
        ContMDiffOn IV IV ∞ e e.source ∧ ContMDiffOn IV IV ∞ e.symm e.target := by
  dsimp only
  intro J hJ
  have hchoice : J = Ioo (0:ℝ) 1 ∨ J = Ioo (-1/2:ℝ) (1/2) := by simpa using hJ
  obtain ⟨a,has,ha,ha',hp⟩ :
      ∃ a : OpenPartialHomeomorph ℝ G, a.source = J ∧
        ContMDiffOn IR IR ∞ a a.source ∧ ContMDiffOn IR IR ∞ a.symm a.target ∧
        (a : ℝ → G) = periodAngle p := by
    rcases hchoice with rfl|rfl
    · obtain ⟨a,hA,_,hP,hS,hI⟩ := periodAngle_puncturedChart p
      exact ⟨a,hA,hS,hI,hP⟩
    · obtain ⟨a,hA,_,hP,hS,hI⟩ := periodAngle_cutChart p
      exact ⟨a,hA,hS,hI,hP⟩
  obtain ⟨e,hsource,hp',hf,hi⟩ := actualPrincipalStripChart_of_branch ε hε y p D hy e₀ ht he he' a ha ha' hp
  exact ⟨e,by rw [← has]; exact hsource,hp',hf,hi⟩

/-- The cut through angle zero is null on the actual auxiliary chart from
the genuine cut branch, for every explicitly measurable base/time window
and every native comparison chart containing its image. -/
theorem actualPrincipalStrip_cut_null
    (ε : ℝ) (hε : 0 < ε) (y : B) (p : PeriodOneCircleCoordinates G)
    (D : Set B) (hy : y ∈ D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (ht : e₀.target = D ×ˢ (univ : Set G))
    (he : ContMDiffOn IL (ModelWithCorners.prod IB IR) ∞ e₀ e₀.source)
    (he' : ContMDiffOn (ModelWithCorners.prod IB IR) IL ∞ e₀.symm e₀.target) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∃ e : OpenPartialHomeomorph V U,
      EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
        (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source ∧
      ∀ (_im : IsManifold IV ∞ U) (_mm : MeasurableSpace U),
      letI := _im
      letI := _mm
      ∀ (W : SymplecticForm V U) (η : LiouvilleMeasure (n := m+1) W) (q : U)
        (A : Set (FB × ℝ)) (_hA : MeasurableSet A)
        (_hwin : A ⊆ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ {t : ℝ | |t| < ε})
        (_hcmp : (principalAngleLastSplit m) ⁻¹' (A ×ˢ ({0} : Set ℝ)) ⊆
          e ⁻¹' (chartAt V q).source),
        η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ ({0} : Set ℝ)))) = 0 := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  obtain ⟨e,hs,hpt,hf,hi⟩ := actualPrincipalStrip_turn_and_cut ε hε y p D hy e₀ ht he he'
    (Ioo (-1/2:ℝ) (1/2)) (by simp)
  refine ⟨e,hpt,?_⟩
  intro im mm W η q A hA hwin hcmp
  letI := im
  letI := mm
  apply liouvilleMeasure_principalAngularCut W η q e hf hi A hA 0
  intro v hv
  refine ⟨?_,hcmp hv⟩
  rw [hs]
  let a := principalEuclideanLinearSplit m v
  have hAwin : (a.1.1,a.2) ∈ A ∧ a.1.2 ∈ ({0} : Set ℝ) := hv
  have hD : (a.1.1,a.2) ∈ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ {t : ℝ | |t| < ε} :=
    hwin hAwin.1
  have ha : a.1.2 = 0 := hAwin.2
  exact ⟨⟨hD.1,by rw [ha]; constructor <;> norm_num⟩,hD.2⟩

end PrincipalBranches

#print axioms linearRechart_id_forward
#print axioms opens_subtype_inverse_smooth
#print axioms principalEuclideanSplit_smooth
#print axioms principalEuclideanSplit_inverse_smooth
#print axioms restrictPrincipalChart_to_euclideanStrip
#print axioms actualPrincipalStripChart_of_branch
#print axioms actualPrincipalStrip_turn_and_cut
#print axioms actualPrincipalStrip_cut_null
end CannasHarness.Smooth.Ch30LocalDHDensity
