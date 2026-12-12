import CannasHarness.Chapter06ClosedEuclideanProjection
import CannasHarness.Chapter06PositiveLipschitzTubeRadius

/-! A single actual ambient domain of unique smooth minimizers and
a safe open domain for normal pairs. The radius takes distance from
its complement and decays at infinity. No compactness of the
embedded base is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06NoncompactNormalSafeRadius
open Ch06ClosedEuclideanProjection Ch06PositiveLipschitzTubeRadius
  Chapter07ActualCompactNearestRetraction
variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

theorem exists_noncompact_normal_pair_domain {e : M→E} (he : ContMDiff IF IE ∞ e)
    (hEmb : IsClosedEmbedding e) (hImm : ∀ p,Injective (mfderiv IF IE e p)) (p₀ : M) :
    let π := closedImageNearest hEmb.isClosed_range p₀
    ∃ (W : Set E) (A : Set (E×E)),
      IsOpen W ∧ range e ⊆ W ∧ ContMDiffOn IE IF ∞ π W ∧
      (∀ q∈W,∀ x,IsNearest e q x → x=π q) ∧
      IsOpen A ∧ (∀ p,(e p,0)∈A) ∧
      ∀ p (v : E),(e p,v)∈A → IsActualNormal (F:=F) e p v →
        e p + v ∈ W ∧ π (e p+v)=p := by
  let π := closedImageNearest hEmb.isClosed_range p₀
  choose O P hO hpO hP hpP hSmooth hUnique hNormal using
    fun p => closedImmersion_local_true_normal_projection he hEmb p (hImm p)
  choose B hB heB using fun p => hEmb.isEmbedding.isInducing.isOpen_iff.mp (hP p)
  let W : Set E := ⋃ p,O p
  let addPair : E×E→E := fun x => x.1+x.2
  let Z (p : M) : Set (E×E) := (Prod.fst ⁻¹' B p) ∩ (addPair ⁻¹' O p)
  let A : Set (E×E) := ⋃ p,Z p
  have hWa : IsOpen W := isOpen_iUnion hO
  have hAZ : IsOpen A := isOpen_iUnion fun p =>
    ((hB p).preimage continuous_fst).inter
      ((hO p).preimage (continuous_fst.add continuous_snd))
  have hπEq (p : M) (q : E) (hq : q∈O p) :
      π q=closedImageNearest hEmb.isClosed_range p q :=
    hUnique p q hq _ (closedImageNearest_isNearest hEmb.isClosed_range p₀ q)
  refine ⟨W,A,hWa,?_,?_,?_,hAZ,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨p,hpO p⟩
  · intro q hq
    obtain ⟨p,hqp⟩ := mem_iUnion.mp hq
    have hx : ContMDiffOn IE IF ∞ π (O p) := (hSmooth p).congr (hπEq p)
    exact (hx.contMDiffAt ((hO p).mem_nhds hqp)).contMDiffWithinAt
  · intro q hq a ha
    obtain ⟨p,hqp⟩ := mem_iUnion.mp hq
    exact (hUnique p q hqp a ha).trans (hπEq p q hqp).symm
  · intro p
    apply mem_iUnion.mpr
    refine ⟨p,?_,?_⟩
    · change e p∈B p
      change p∈e ⁻¹' B p
      rw [heB p]
      exact hpP p
    · change e p+0∈O p
      rw [add_zero]
      exact hpO p
  · intro p v hp hv
    obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    have hpB : p∈P x := by
      rw [← heB x]
      exact hx.1
    have hq : e p+v∈O x := hx.2
    refine ⟨mem_iUnion.mpr ⟨x,hq⟩,?_⟩
    have hv' : IsActualNormal (F:=F) e p (e p+v-e p) :=
      (add_sub_cancel_left (e p) v).symm ▸ hv
    exact (hπEq x _ hq).trans ((hNormal x _ hq p hpB hv').symm)

def pairClearance (A : Set (E×E)) (y : E) : ℝ := by
  classical
  exact if (Aᶜ).Nonempty then Metric.infDist (y,0) Aᶜ else 1

omit [InnerProductSpace ℝ E] in
theorem continuous_pairClearance (A : Set (E×E)) : Continuous (pairClearance A) := by
  classical
  unfold pairClearance
  split_ifs
  · exact (Metric.continuous_infDist_pt Aᶜ).comp (continuous_id.prodMk continuous_const)
  · exact continuous_const

omit [InnerProductSpace ℝ E] in
theorem pairClearance_positive {A : Set (E×E)} (hA : IsOpen A)
    {y : E} (hy : (y,0)∈A) : 0 < pairClearance A y := by
  classical
  unfold pairClearance
  split_ifs with h
  · exact (hA.isClosed_compl.notMem_iff_infDist_pos h).mp (not_not.mpr hy)
  · norm_num

omit [InnerProductSpace ℝ E] in
theorem short_pair_in_domain {A : Set (E×E)} {y v : E}
    (hv : ‖v‖<pairClearance A y) : (y,v)∈A := by
  by_contra h
  have hA : (Aᶜ).Nonempty := ⟨(y,v),h⟩
  have hle := Metric.infDist_le_dist_of_mem (x:=(y,0)) (show (y,v)∈Aᶜ from h)
  have heq : dist ((y,0):E×E) (y,v)=‖v‖ := by
    rw [Prod.dist_eq,dist_self,dist_zero_left,max_eq_right (norm_nonneg _)]
  rw [heq] at hle
  exact hv.not_ge (by simpa [pairClearance,hA] using hle)

omit [InnerProductSpace ℝ E] in
theorem positive_varying_radius_in_actual_pair_domain {e : M→E}
    (he : Continuous e) {A : Set (E×E)} (hA : IsOpen A)
    (hAZ : ∀ p,(e p,0)∈A) :
    ∃ ε : M→ℝ, Continuous ε ∧ (∀ p,0<ε p) ∧
      (∀ δ > (0:ℝ), ∃ R : ℝ, 0<R ∧ ∀ p,R≤‖e p‖ → ε p<δ) ∧
      ∀ p (v : E),‖v‖<ε p→(e p,v)∈A := by
  let X := range e
  let f : X→ℝ := fun p => pairClearance A p.val
  let a := decayingBudget X f
  let r := nearestSafeRadius a
  let g : M→X := fun p => ⟨e p,mem_range_self p⟩
  let ε := r ∘ g
  have hfa : Continuous f := (continuous_pairClearance A).comp continuous_subtype_val
  have hf (p : X) : 0<f p := by
    obtain ⟨x,hx⟩ := p.property
    exact pairClearance_positive hA (hx ▸ hAZ x)
  have haa (p : X) : 0<a p := decayingBudget_positive X f hf p
  have hca : Continuous a := decayingBudget_continuous X f hfa
  refine ⟨ε,(nearestSafeRadius_continuous a (fun p=>(haa p).le)).comp (he.subtype_mk _),
    (fun p=>nearestSafeRadius_pos a haa hca (g p)),?_,?_⟩
  · intro δ hδ
    obtain ⟨R,hR,hsmall⟩ := nearestSafeRadius_decays_at_infinity X f hf δ hδ
    exact ⟨R,hR,fun p hp=>hsmall (g p) hp⟩
  · intro p v hv
    apply short_pair_in_domain
    refine hv.trans_le ?_
    have e₁ := nearestSafeRadius_le a (fun q => (haa q).le) (g p)
    have e₂ : a (g p)≤f (g p) := min_le_left _ _
    change ε p ≤ f (g p)
    change r (g p) ≤ f (g p)
    exact e₁.trans (by linarith [e₂,(haa (g p)).le])

#print axioms exists_noncompact_normal_pair_domain
#print axioms short_pair_in_domain
#print axioms positive_varying_radius_in_actual_pair_domain
end CannasHarness.Ch06NoncompactNormalSafeRadius
