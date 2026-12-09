import CannasHarness.CodexAIGCChapter30CouplingBundledStrip

/-! Cannas da Silva §30.2 Lemma 30.5, PDF201/printed193 b002.
Independent of any existence theorem for global Liouville measures. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30CouplingNearZero
open Ch17HodgeCovector Ch30LocalDHDensity

section ChangeModel
variable {P Q M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace M] [ChartedSpace P M]
local notation "IP" => 𝓘(ℝ,P)
local notation "IQ" => 𝓘(ℝ,Q)

/-- Postcompose the actual native charts with a fixed real continuous linear
equivalence. The manifold itself and its topology do not change. -/
@[implicit_reducible]
def linearRechart (L : P ≃L[ℝ] Q) : ChartedSpace Q M where
  atlas := (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M
  chartAt x := (chartAt P x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source P x, mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt P x,chart_mem_atlas P x,rfl⟩

theorem linearRechart_isManifold [IsManifold IP ∞ M] (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    IsManifold IQ ∞ M := by
  letI := linearRechart (M := M) L
  refine isManifold_of_contDiffOn IQ ∞ M ?_
  intro e e' he he'
  obtain ⟨a,ha,rfl⟩ := (show e ∈ (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M from he)
  obtain ⟨a',ha',rfl⟩ := (show e' ∈ (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M from he')
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  let c := a.symm.trans a'
  let d := l.symm.trans (c.trans l)
  have hd : ((a.trans l).symm.trans (a'.trans l)) = d := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    unfold d c
    simp only [OpenPartialHomeomorph.trans_assoc]
  have hc : ContDiffOn ℝ ∞ c c.source := by
    have h := (mem_groupoid_of_pregroupoid.mp ((contDiffGroupoid ∞ IP).compatible ha ha')).1
    simpa [c,contDiffPregroupoid] using h
  have hmap : MapsTo L.symm d.source c.source := by
    intro x hx
    exact (show x ∈ l.symm.source ∩ l.symm ⁻¹' (c.trans l).source from hx).2.1
  have hsm : ContDiffOn ℝ ∞ d d.source := by
    exact L.contDiff.comp_contDiffOn (hc.comp L.symm.contDiff.contDiffOn hmap)
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    preimage_id,range_id,inter_univ]
  change ContDiffOn ℝ ∞ ((a.trans l).symm.trans (a'.trans l))
    ((a.trans l).symm.trans (a'.trans l)).source
  rw [hd]
  exact hsm

/-- The identity on points, changed only from the recharted atlas to the
original atlas, is genuinely smooth, with literal inverse model derivative. -/
theorem linearRechart_id_derivative (L : P ≃L[ℝ] Q) (x : M) :
    letI := linearRechart (M := M) L
    ContMDiffAt IQ IP ∞ (id : M → M) x ∧
    (mfderiv IQ IP (id : M → M) x : Q →L[ℝ] P) = L.symm.toContinuousLinearMap := by
  letI := linearRechart (M := M) L
  let c := chartAt P x
  let d := chartAt Q x
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  have hE : d = c.trans l := rfl
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source P x)
  have hV : d x ∈ d.target := d.map_source (mem_chart_source Q x)
  have hlocal : (c ∘ d.symm) =ᶠ[𝓝 (d x)] L.symm := by
    filter_upwards [d.open_target.mem_nhds hV] with y hy
    rw [hE] at hy
    have ht : L.symm y ∈ c.target := hy.2
    change c (d.symm y) = L.symm y
    rw [hE]
    exact c.right_inv ht
  have hW : writtenInExtChartAt IQ IP x (id : M → M) =ᶠ[𝓝 (d x)] L.symm :=
    hlocal
  have hmd : ContMDiffAt IQ IP ∞ (id : M → M) x := by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id,?_⟩
    change ContDiffWithinAt ℝ ∞ (c ∘ d.symm) (range (IQ : Q → Q)) (d x)
    exact (L.symm.contDiff.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt
  refine ⟨hmd,?_⟩
  have hdiff := hmd.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hR : Set.range (IQ : Q → Q) = Set.univ := by simp
  have hC : extChartAt IQ x x = d x := rfl
  simp only [mfderiv,hdiff,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IQ IP x (id : M → M)) (d x) = _
  rw [hW.fderiv_eq]
  exact L.symm.toContinuousLinearMap.fderiv

/-- Transport the genuinely bundled form by pulling back along the
identity diffeomorphism of the recharted underlying manifold. -/
theorem symplecticForm_linearRechart
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [IsManifold IP ∞ M]
    (W : SymplecticForm P M) (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    letI := linearRechart_isManifold (M := M) L
    ∃ W' : SymplecticForm Q M, ∀ x : M,
      (show AlternatingFiber Q 2 from W'.form x) =
      (show AlternatingFiber P 2 from W.form x).compContinuousLinearMap L.symm.toContinuousLinearMap := by
  letI := linearRechart (M := M) L
  letI := linearRechart_isManifold (M := M) L
  let A : Form Q M 2 := Form.pullback (id : M → M) W.form
  have hId : ContMDiff IQ IP ∞ (id : M → M) :=
    fun x => (linearRechart_id_derivative L x).1
  have hA : A.IsSmooth := Ch23ProperSlice.form₂_pullback_smooth _ hId W.form W.isSymplectic.1
  have hW0 : ∀ x : M, W.form.exteriorDerivative x = 0 := by
    intro x
    let c := chartAt P x
    have h := W.isSymplectic.2.1 x (c x) (c.map_source (mem_chart_source P x))
    change (extDerivWithin (Form.inChart W.form x) c.target (c x)).compContinuousLinearMap _ = 0
    rw [h]
    rfl
  have hD (x : M) : A.exteriorDerivative x = 0 := by
    change (Form.pullback (id : M → M) W.form (E := Q)).exteriorDerivative x = 0
    rw [Ch02Cotangent.exteriorDerivative_pullback_real _ hId W.form W.isSymplectic.1 x,hW0]
    rfl
  have hEq (x : M) : (show AlternatingFiber Q 2 from A x) =
      (show AlternatingFiber P 2 from W.form x).compContinuousLinearMap L.symm.toContinuousLinearMap := by
    change (W.form x).compContinuousLinearMap (mfderiv IQ IP (id : M → M) x) = _
    rw [(linearRechart_id_derivative L x).2]
  have hn : A.IsNondegenerate := by
    intro x u hu
    apply L.symm.injective
    rw [map_zero]
    apply W.isSymplectic.2.2 x
    intro v
    obtain ⟨q,rfl⟩ := L.symm.surjective v
    have h := hu q
    change (show AlternatingFiber Q 2 from A x) ![u,q] = 0 at h
    rw [hEq] at h
    change (W.form x) (L.symm ∘ ![u,q]) = 0 at h
    have htuple : (L.symm : Q → P) ∘ ![u,q] = ![L.symm u,L.symm q] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  exact ⟨⟨A,hA,isClosed_of_native_exteriorDerivative_zero A hA hD,hn⟩,hEq⟩

end ChangeModel
/-- The canonical last-coordinate volume splitting is also a genuine
continuous real-linear equivalence of the cylinder model. -/
def euclideanLastLinearSplit (d : ℕ) : RealCoordinates (d+1) ≃L[ℝ] (RealCoordinates d × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (euclideanLastSplit d).toEquiv
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

section Cylinder
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z] [CompactSpace Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local instance (priority := 10) EuclideanStripNativeCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance EuclideanStripNativeManifold : IsManifold 𝓘(ℝ,EL × ℝ) ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,EL).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- The actual open-strip coupling tensor as a standard Euclidean-model
symplectic form, on the same underlying open-submanifold points.
No compatible global measure has been assumed or chosen. -/
theorem couplingForm_euclideanOpenStrip
    (ψ : SmoothAction ℝ G EL Z) (π : Z → B) (P : IsPrincipalBundle (F := FL) ψ π)
    (w : SymplecticForm FL B) (α : Form EL Z 1) (hα : IsNormalizedCircleConnection ψ α) :
    ∃ ε : ℝ, 0 < ε ∧
      let U := momentOpenStrip Z ε
      let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
      letI := linearRechart (M := U) L
      letI := linearRechart_isManifold (M := U) L
      ∃ W : SymplecticForm V U, ∀ z : U,
        (show AlternatingFiber V 2 from W.form z) =
          (show AlternatingFiber (EL × ℝ) 2 from couplingForm π w α z.val).compContinuousLinearMap
            L.symm.toContinuousLinearMap := by
  obtain ⟨ε,hε,W,hW⟩ := couplingForm_bundledOpenStrip ψ π P w α hα
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  refine ⟨ε,hε,?_⟩
  obtain ⟨W',hW'⟩ := symplecticForm_linearRechart W L
  refine ⟨W',fun z => (hW' z).trans ?_⟩
  rw [hW]
  change ((show AlternatingFiber (EL × ℝ) 2 from couplingForm π w α z.val).compContinuousLinearMap (mfderiv 𝓘(ℝ,EL × ℝ) 𝓘(ℝ,EL × ℝ) (Subtype.val : U → Z × ℝ) z)).compContinuousLinearMap L.symm.toContinuousLinearMap = _
  rw [opens_subtype_val_mfderiv U z]
  rfl

end Cylinder

#print axioms linearRechart_isManifold
#print axioms linearRechart_id_derivative
#print axioms symplecticForm_linearRechart
#print axioms couplingForm_euclideanOpenStrip
end CannasHarness.Smooth.Ch30CouplingNearZero
