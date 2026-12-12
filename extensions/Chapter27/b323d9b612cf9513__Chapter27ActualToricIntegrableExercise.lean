import CannasHarness.Chapter27ActualToricIntegrableRank
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Cannas, §27.2's original integrable-system exercise (178 zero-based,
printed p.171), with Definition 18.10.  Use the live, independently checked
Homework 21 fixed-subgroup atlas and real-line closure.  No historical
full-rank/convexity object (or unrelated orbit theorem) is rebuilt. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualToricIntegrability
open Ch27HW21RealHessian Ch27HW21ArbitraryFixed Ch27HW21Ineffective
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

/-- The argument is local on the actual chart domains. This is a narrow
linking lemma, not a separate piece of original textbook coverage. -/
private theorem toricChartedBaire {E M : Type} [TopologicalSpace E] [BaireSpace E]
    [TopologicalSpace M] [ChartedSpace E M] : BaireSpace M := by
  constructor
  intro O hOpen hDense
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨p,hp⟩ := hUn
  let e := chartAt E p
  letI : BaireSpace e.source :=
    (e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding).baireSpace
  let V (n : ℕ) := (Subtype.val : e.source → M) ⁻¹' O n
  have hV (n : ℕ) : IsOpen (V n) := (hOpen n).preimage continuous_subtype_val
  have hVD (n : ℕ) : Dense (V n) :=
    (hDense n).preimage e.open_source.isOpenEmbedding_subtypeVal.isOpenMap
  obtain ⟨q,hqU,hqV⟩ := (dense_iInter_of_isOpen_nat hV hVD).inter_open_nonempty
    ((Subtype.val : e.source → M) ⁻¹' U) (hU.preimage continuous_subtype_val)
    ⟨⟨p,mem_chart_source E p⟩,hp⟩
  exact ⟨q,hqU,mem_iInter.mpr (fun n => mem_iInter.mp hqV n)⟩

section density
variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M]
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "C" => (B →L[ℝ] ℝ)
local instance toricEffectiveAtlas : ChartedSpace B T := standardCircleProductChartedSpace K

private def integralCircle (k : K → ℤ) : Circle →* T where
  toFun z i := z ^ (k i)
  map_one' := funext (fun _ => one_zpow _)
  map_mul' z s := funext (fun _ => mul_zpow z s _)

omit [Fintype K] in
private theorem integralCircle_nontrivial {k : K → ℤ} (hk : k ≠ 0) :
    ∃ z : Circle, integralCircle k z ≠ 1 := by
  classical
  have hi : ∃ i : K, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i,hi⟩ := hi
  have hiR : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  let z := Circle.exp (Real.pi / (k i : ℝ))
  refine ⟨z,fun h => Circle.exp_pi_ne_one ?_⟩
  have he : z ^ (k i) = Circle.exp Real.pi := by
    rw [show z = Circle.exp (Real.pi / (k i : ℝ)) from rfl,← Circle.exp_intCast_mul,
      mul_comm (k i : ℝ),div_mul_cancel₀ _ hiR]
  exact he.symm.trans (congrFun h i)

omit [ConnectedSpace M] in
private theorem interior_toricFixed_isClopen (ψ : SmoothAction B T E M) (G : Subgroup T) :
    IsClopen (interior (hw21SubgroupFix ψ G)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro p hp
  let S := hw21SubgroupFix ψ G
  have hFix : p ∈ S := closure_minimal interior_subset (hw21SubgroupFix_closed ψ G) hp
  obtain ⟨e,hpE,_,_,hE⟩ := hw21ActualArbitrarySubgroupFixedChart ψ G p hFix
  let Q := e.source ∩ interior S
  have hQ : IsOpen Q := e.open_source.inter isOpen_interior
  have hQn : Q.Nonempty := (mem_closure_iff_nhds.mp hp) e.source (e.open_source.mem_nhds hpE)
  have hIm : IsOpen (e '' Q) := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hQ inter_subset_left
  let W := hw21SubgroupFixedTangent ψ G p
  have hInc : e '' Q ⊆ (W : Set E) := by
    rintro y ⟨q,hq,rfl⟩
    exact (hE q hq.1).mp (interior_subset hq.2)
  have hW : W = ⊤ := W.eq_top_of_nonempty_interior'
    ((hQn.image e).mono (interior_maximal hInc hIm))
  have heS : e.source ⊆ S := by
    intro q hq
    apply (hE q hq).mpr
    change e q ∈ W
    rw [hW]
    exact Submodule.mem_top
  exact interior_maximal heS e.open_source hpE

/-- On the original connected manifold, each nonzero integral circle
has a closed nowhere dense fixed set if the original action is effective. -/
private theorem toricFixInteger_complement_dense (ψ : SmoothAction B T E M)
    (hEff : ∀ g : T, (∀ p : M, ψ.action g p = p) → g = 1)
    (k : K → ℤ) (hk : k ≠ 0) :
    IsOpen (hw21SubgroupFix ψ (integralCircle k).range)ᶜ ∧
      Dense (hw21SubgroupFix ψ (integralCircle k).range)ᶜ := by
  refine ⟨(hw21SubgroupFix_closed ψ _).isOpen_compl,?_⟩
  apply interior_eq_empty_iff_dense_compl.mp
  rcases isClopen_iff.mp (interior_toricFixed_isClopen ψ (integralCircle k).range) with h|h
  · exact h
  · obtain ⟨z,hz⟩ := integralCircle_nontrivial hk
    exfalso
    apply hz
    apply hEff
    intro p
    have hp : p ∈ hw21SubgroupFix ψ (integralCircle k).range :=
      interior_subset (h.symm ▸ mem_univ p)
    exact hp ⟨integralCircle k z,⟨z,rfl⟩⟩

/-- Direct narrow native link from the new rank bridge and the accepted
arbitrary-real-direction fixed-closure lemma.  Obtain full-rank source
points densely from actual effectivity, not as a supplied hypothesis. -/
theorem actualToricMoment_surjective_dense (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → C) (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : T, (∀ p : M, ψ.action g p = p) → g = 1) :
    Dense {p : M | Surjective (hw21OriginalMomentDerivative (E := E) μ p)} := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : BaireSpace M := toricChartedBaire (E := E)
  let J := {k : K → ℤ // k ≠ 0}
  let O (k : J) : Set M := (hw21SubgroupFix ψ (integralCircle k.1).range)ᶜ
  have hD : Dense (⋂ k, O k) :=
    dense_iInter_of_isOpen (fun k => (toricFixInteger_complement_dense ψ hEff k.1 k.2).1)
      (fun k => (toricFixInteger_complement_dense ψ hEff k.1 k.2).2)
  apply hD.mono
  intro p hp
  change Surjective (hw21OriginalMomentDerivative (E := E) μ p)
  apply (actualToric_continuousDual_surjective_iff _).mpr
  intro X hX
  by_contra hn
  obtain ⟨x,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
  have hx : x ≠ 0 := by
    intro h
    apply hn
    rw [h,map_zero]
  have hzero : (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact (hw21MomentDirection_diffEval ψ w μ hμ _ p z).trans (hX z)
  have hFix := (hw21RealMomentCritical_actual ψ w μ hμ x p).mp hzero
  obtain ⟨k,hk,hkFix⟩ := hw21RealClosure_contains_integralCircle x hx
  have hFixK : p ∈ hw21SubgroupFix ψ (integralCircle k).range := by
    rintro ⟨g,⟨z,rfl⟩⟩
    exact hFix ⟨integralCircle k z,hkFix z⟩
  exact mem_iInter.mp hp ⟨k,hk⟩ hFixK

end density

section assemble
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "N" => Fin (n+1)
local notation "T" => (N → Circle)
local notation "B" => CircleProductModel N
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "C" => (B →L[ℝ] ℝ)
local instance toricExerciseAtlas :
    ChartedSpace (CircleProductModel (Fin (n+1))) (Fin (n+1) → Circle) :=
  standardCircleProductChartedSpace _

/-- The literal clauses of Definition 18.10 on the original data. The
Poisson evaluations are those of Definition 18.5 on the actual smooth
Hamiltonian fields (with uniqueness proved), not an abstract bracket. -/
structure OriginalToricIntegrability
    (ψ : SmoothAction B T E M) (w : SymplecticForm E M) (μ : M → C)
    (S : HamiltonianSystem E M) : Prop where
  sameForm : S.symplectic = w
  first : S.hamiltonian = hw21OriginalMomentComponent μ 0
  halfDimension : 2 * (n+1) = Module.finrank ℝ E
  hamiltonianFields : ∀ i : N, IsHamiltonianVectorField w
    (hw21OriginalMomentComponent μ i) (actualToricFundamentalField ψ (actualStockPeriodExponentialJet (Pi.single i 1)))
  involutive : ∀ (i j : N) (p : M),
    Form.eval₂ w.form p (ψ.fundamental (actualStockPeriodExponentialJet (Pi.single i 1)) p)
      (ψ.fundamental (actualStockPeriodExponentialJet (Pi.single j 1)) p) = 0
  firstIntegrals : ∀ (i : N) (γ : ℝ → M) (a b : ℝ),
    IsMIntegralCurveOn (I := IM) γ
      (ψ.fundamental (actualStockPeriodExponentialJet (Pi.single (0:N) 1))) (Icc a b) →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      hw21OriginalMomentComponent μ i (γ s) = hw21OriginalMomentComponent μ i (γ t)
  independentOnOpenDense : ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
    LinearIndependent (M := E →ₗ[ℝ] ℝ) ℝ (fun i : N =>
      (mfderiv IM IR (hw21OriginalMomentComponent μ i) p : E →L[ℝ] ℝ).toLinearMap)
  actualCompleteCoordinateCurves : ∀ (i : N) (p : M),
    let γ := actualToricOrbit ψ (Pi.single i 1) p
    γ 0 = p ∧ IsMIntegralCurve (I := IM) γ
      (ψ.fundamental (actualStockPeriodExponentialJet (Pi.single i 1)))

variable [T2Space M] [ConnectedSpace M]

/-- The original exercise in its adjacent connected toric-manifold
context, for positive rank (the printed definition chooses a first
Hamiltonian). Compactness of the source is not needed in the proof. -/
theorem actual_original_toric_moment_integrable_system
    (ψ : SmoothAction B T E M) (w : SymplecticForm E M) (μ : M → C)
    (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : T, (∀ p : M, ψ.action g p = p) → g = 1)
    (hdim : 2 * (n+1) = Module.finrank ℝ E) :
    ∃ S : HamiltonianSystem E M, OriginalToricIntegrability ψ w μ S := by
  let u (i : N) := actualStockPeriodExponentialJet (Pi.single i (1:ℝ))
  let F (i : N) := actualToricFundamentalField ψ (u i)
  have hF : ∀ i : N, IsHamiltonianVectorField w (hw21OriginalMomentComponent μ i) (F i) :=
    fun i => actualToricMoment_hamiltonianField ψ w μ hμ (u i)
  let S : HamiltonianSystem E M := ⟨w,hw21OriginalMomentComponent μ 0,(hF 0).1⟩
  refine ⟨S,⟨rfl,rfl,hdim,hF,?_,?_,?_,?_⟩⟩
  · intro i j p
    exact actualToricMoment_pairwise_poisson ψ w μ hμ (u i) (u j) (F i) (F j) (hF i) (hF j) p
  · intro i γ a b hγ s hs t ht
    exact actualToricMoment_firstIntegral ψ w μ hμ (u i) (u 0) γ a b hγ hs ht
  · let U : Set M := {p | Surjective (hw21OriginalMomentDerivative (E := E) μ p)}
    exact ⟨U,actualToric_manifold_surjective_mfderiv_isOpen hμ.smooth,
      actualToricMoment_surjective_dense ψ w μ hμ hEff,
      fun p hp => (actualToricMoment_independent_iff_surjective ψ w μ hμ p).mpr hp⟩
  · intro i p
    exact ⟨actualToricOrbit_zero ψ (Pi.single i 1) p,
      actualToricOrbit_integralCurve ψ (Pi.single i 1) p⟩

end assemble

#print axioms actualToricMoment_surjective_dense
#print axioms actual_original_toric_moment_integrable_system
end CannasHarness.Smooth.Ch27ActualToricIntegrability
