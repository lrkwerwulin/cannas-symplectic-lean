import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupFixed
import CannasHarness.Chapter28ActualSourceActionCoordinateWindow
import CannasHarness.Chapter28ActualStockParameterRetraction

/-!
# Genuine parameter neighborhoods of an arbitrary compact subgroup

The subgroup has only its inherited topological group structure.
All differentiability takes place in the original ambient torus
and one unchanged manifold chart, also for inverse parameters.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualStockParameterRetraction

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "P" => (K → ℂ)
local notation "IM" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,D)
local notation "IP" => 𝓘(ℝ,P)
local instance hw21ParameterAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21ParameterManifold : IsManifold IT ∞ T := standardCircleProductIsManifold K
local instance hw21ParameterLie : LieGroup IT ∞ T := standardCircleProductLieGroup K

/-- The actual largest invariant open part of the chart, for this
subgroup. It need not be invariant under the whole torus. -/
def hw21SubgroupWindowCore (ψ : SmoothAction D T E M) (G : Subgroup T) (W : Set M) : Set M :=
  {p | ∀ g : G, ψ.action g p ∈ W}

theorem hw21SubgroupWindowCore_subset (ψ : SmoothAction D T E M) (G : Subgroup T) (W : Set M) :
    hw21SubgroupWindowCore ψ G W ⊆ W := by
  intro p hp
  have h := hp 1
  change ψ.action 1 p ∈ W at h
  rwa [ψ.one] at h

theorem hw21SubgroupWindowCore_invariant (ψ : SmoothAction D T E M) (G : Subgroup T) (W : Set M)
    (g : G) {p : M} (hp : p ∈ hw21SubgroupWindowCore ψ G W) :
    ψ.action g p ∈ hw21SubgroupWindowCore ψ G W := by
  intro a
  rw [←ψ.mul]
  exact hp (a*g)

theorem hw21SubgroupWindowCore_isOpen (ψ : SmoothAction D T E M) (G : Subgroup T)
    (hG : IsCompact (G : Set T)) {W : Set M} (hW : IsOpen W) :
    IsOpen (hw21SubgroupWindowCore ψ G W) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let Z := {q : M × T | ψ.action q.2 q.1 ∈ W}
  have hZ : IsOpen Z := hW.preimage
    (ψ.smooth.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hSub : ({p} : Set M) ×ˢ (G : Set T) ⊆ Z := by
    rintro ⟨q,g⟩ ⟨hq,hg⟩
    obtain rfl : q = p := hq
    exact hp ⟨g,hg⟩
  obtain ⟨U,V,hU,_,hpU,hGV,hUV⟩ := generalized_tube_lemma isCompact_singleton hG hZ hSub
  filter_upwards [hU.mem_nhds (hpU (mem_singleton p))] with q hq
  intro g
  exact (show (q,g.val) ∈ Z from hUV (show (q,g.val) ∈ U ×ˢ V from ⟨hq,hGV g.property⟩))

def hw21CenteredDomain (p : M) : Set E := {x | x + chartAt E p p ∈ (chartAt E p).target}

def hw21AmbientCoordinateDomain (ψ : SmoothAction D T E M) (p : M) : Set (E × T) :=
  {q | q.1 ∈ hw21CenteredDomain p ∧ ψ.action q.2 (actualSourceCenteredInverse p q.1) ∈ (chartAt E p).source}

omit [NormedSpace ℝ E] in
theorem hw21CenteredDomain_open (p : M) : IsOpen (hw21CenteredDomain (E := E) p) :=
  (chartAt E p).open_target.preimage (continuous_id.add continuous_const)

theorem hw21AmbientCoordinateDomain_open (ψ : SmoothAction D T E M) (p : M) :
    IsOpen (hw21AmbientCoordinateDomain ψ p) := by
  let X := hw21CenteredDomain (E := E) p ×ˢ (univ : Set T)
  have hInv : ContinuousOn (actualSourceCenteredInverse (E := E) p) (hw21CenteredDomain p) :=
    (chartAt E p).continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h)
  have hF : ContinuousOn (fun q : E × T => ψ.action q.2 (actualSourceCenteredInverse p q.1)) X :=
    ψ.smooth.continuous.continuousOn.comp
      (continuous_snd.continuousOn.prodMk
        (hInv.comp continuous_fst.continuousOn (fun q (hq : q ∈ X) => hq.1))) (mapsTo_univ _ _)
  have h := hF.isOpen_inter_preimage ((hw21CenteredDomain_open p).prod isOpen_univ) (chartAt E p).open_source
  have he : hw21AmbientCoordinateDomain ψ p =
      X ∩ (fun q : E × T => ψ.action q.2 (actualSourceCenteredInverse p q.1)) ⁻¹' (chartAt E p).source := by
    ext q
    simp only [hw21AmbientCoordinateDomain,X,mem_inter_iff,mem_prod,
      mem_univ,and_true,mem_preimage,mem_setOf_eq]
  rw [he]
  exact h

/-- At a point genuinely fixed by a compact subgroup, one actual
product neighborhood works for the original action and its inverse
parameter, including all nearby parameters in the ambient torus. -/
theorem hw21Subgroup_bilateral_parameter_window (ψ : SmoothAction D T E M) (G : Subgroup T)
    (hG : IsCompact (G : Set T)) (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    ∃ (U : Set E) (V : Set T), IsOpen U ∧ (0:E) ∈ U ∧ IsOpen V ∧ (G : Set T) ⊆ V ∧
      U ×ˢ V ⊆ hw21AmbientCoordinateDomain ψ p ∩
        (fun q : E × T => (q.1,q.2⁻¹)) ⁻¹' hw21AmbientCoordinateDomain ψ p := by
  let Z := hw21AmbientCoordinateDomain ψ p ∩
        (fun q : E × T => (q.1,q.2⁻¹)) ⁻¹' hw21AmbientCoordinateDomain ψ p
  have hA := hw21AmbientCoordinateDomain_open ψ p
  have hZ : IsOpen Z := hA.inter (hA.preimage (continuous_fst.prodMk (continuous_inv.comp continuous_snd)))
  have h0 (a : G) : ((0:E),a.val) ∈ hw21AmbientCoordinateDomain ψ p := by
    refine ⟨?_,?_⟩
    · change (0:E) + chartAt E p p ∈ (chartAt E p).target
      rw [zero_add]
      exact (chartAt E p).map_source (mem_chart_source E p)
    · change ψ.action a (actualSourceCenteredInverse p (0:E)) ∈ (chartAt E p).source
      rw [actualSourceCenteredInverse_zero, hp a]
      exact mem_chart_source E p
  have hSub : ({0} : Set E) ×ˢ (G : Set T) ⊆ Z := by
    rintro ⟨x,g⟩ ⟨hx,hg⟩
    obtain rfl : x = (0:E) := hx
    exact ⟨h0 ⟨g,hg⟩,h0 (⟨g,hg⟩ : G)⁻¹⟩
  obtain ⟨U,V,hU,hV,h0U,hGV,hUV⟩ := generalized_tube_lemma isCompact_singleton hG hZ hSub
  exact ⟨U,V,hU,h0U (mem_singleton 0),hV,hGV,hUV⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem hw21AmbientCoordinateAction_smooth (ψ : SmoothAction D T E M) (p : M) :
    ContMDiffOn ((IM).prod IT) IM ∞ (actualSourceCenteredAction ψ p) (hw21AmbientCoordinateDomain ψ p) := by
  let S := hw21AmbientCoordinateDomain ψ p
  have h0 : ContMDiff IM IM ∞ (fun x : E => x + chartAt E p p) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hInv₀ : ContMDiffOn IM IM ∞ (actualSourceCenteredInverse (E:=E) p) (hw21CenteredDomain p) :=
    (show ContMDiffOn IM IM ∞ (chartAt E p).symm (chartAt E p).target from contMDiffOn_chart_symm).comp
      h0.contMDiffOn (fun _ hq => hq)
  have hInv : ContMDiffOn ((IM).prod IT) IM ∞
      (fun q : E × T => actualSourceCenteredInverse (E:=E) p q.1) S :=
    hInv₀.comp contMDiffOn_fst (fun q (hq : q ∈ S) => hq.1)
  have hA : ContMDiffOn ((IM).prod IT) IM ∞
      (fun q : E × T => ψ.action q.2 (actualSourceCenteredInverse p q.1)) S :=
    (ψ.smooth.contMDiffOn (s := (univ : Set (T × M)))).comp (contMDiffOn_snd.prodMk hInv)
      (fun _ _ => mem_univ _)
  exact (actualSourceCenteredChart_contMDiffOn p).comp hA (fun q (hq : q ∈ S) => hq.2)

/-- The exact ambient lift now works for an arbitrary open
parameter window, not only for an entire torus as previously. -/
theorem hw21ActualParameterWindowLift (F : E × T → E) {U : Set E} {V : Set T}
    (hV : IsOpen V) (hF : ContMDiffOn ((IM).prod IT) IM ∞ F (U ×ˢ V)) :
    ∃ W : Set P, IsOpen W ∧ (∀ g ∈ V, actualStockParameterEmbedding g ∈ W) ∧
      ∃ A : E × P → E, ContDiffOn ℝ ∞ A (U ×ˢ W) ∧
        ∀ (x : E) (g : T), A (x,actualStockParameterEmbedding g) = F (x,g) := by
  let W₀ := (actualStockParameterNeighborhood (K:=K) : Set P)
  let W := W₀ ∩ (actualStockParameterRetraction (K:=K)) ⁻¹' V
  let A (q : E × P) := F (q.1,actualStockParameterRetraction q.2)
  have hW : IsOpen W := actualStockParameterRetraction_contMDiffOn.continuousOn.isOpen_inter_preimage
    (actualStockParameterNeighborhood (K:=K)).isOpen hV
  have hg (g : T) (hg : g ∈ V) : actualStockParameterEmbedding g ∈ W := by
    refine ⟨actualStockParameterEmbedding_mem g,?_⟩
    change actualStockParameterRetraction (actualStockParameterEmbedding g) ∈ V
    rwa [actualStockParameterRetraction_at_embedding]
  have hP : ContMDiffOn ((IM).prod IP) ((IM).prod IT) ∞
      (fun q : E × P => (q.1,actualStockParameterRetraction q.2)) (U ×ˢ W) :=
    contMDiffOn_fst.prodMk
      (actualStockParameterRetraction_contMDiffOn.comp contMDiffOn_snd
        (fun _ x => x.2.1))
  have h := hF.comp hP (fun q hq => show (q.1,actualStockParameterRetraction q.2) ∈ U ×ˢ V from
    ⟨hq.1,hq.2.2⟩)
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
  refine ⟨W,hW,hg,A,h.contDiffOn,?_⟩
  intro x g
  change F (x,actualStockParameterRetraction (actualStockParameterEmbedding g)) = F (x,g)
  rw [actualStockParameterRetraction_at_embedding]

#print axioms hw21SubgroupWindowCore_isOpen
#print axioms hw21Subgroup_bilateral_parameter_window
#print axioms hw21AmbientCoordinateAction_smooth
#print axioms hw21ActualParameterWindowLift
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
