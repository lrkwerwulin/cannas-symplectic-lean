import CannasHarness.Chapter09WeinsteinNativeC1Transfer
import CannasHarness.Chapter09ActualSectionDictionary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ActualGraphReparametrization
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09CotangentTubePullback
open Ch03NativeCotangentSection Ch09ActualSectionDictionary
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Literal native section meets the zero section at p iff the actual
one-form tensor is zero at p. -/
theorem section_zero_iff (μ : Form F N 1) (p : N) :
    cotangentSection μ p = zero p ↔ μ p = 0 := by
  constructor
  · intro h
    have hη := congrArg (fun z : C => (show StrongDual ℝ F from z.snd)) h
    change oneCovector (E := F) (show F [⋀^Fin 1]→L[ℝ]ℝ from μ p) = 0 at hη
    apply (oneCovector (E := F)).injective
    simpa only [map_zero] using hη
  · intro h
    change (⟨p,(ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)).symm (μ p)⟩ : C) = ⟨p,0⟩
    rw [h,map_zero]

/-- Actual reparametrization by an ACTUAL native projection diffeomorphism
constructs the actual closed one-form from its tautological pullback.
The next theorem constructs that diffeomorphism from C1-nearness. -/
theorem reparametrize_actual_lift (L : N → C) (hL : ContMDiff IF IC ∞ L)
    (hIsotropic : Form.pullback (E := F) L (canonicalCotangentForm (E := F) (M := N)) = 0)
    (ψ : N ≃ₘ⟮IF,IF⟯ N) (hπ : (fun z : C => z.proj) ∘ L = (ψ : N → N)) :
    ∃ μ : Form F N 1, μ.IsSmooth ∧ μ.IsClosed ∧
      L = cotangentSection μ ∘ (ψ : N → N) := by
  let s : N → C := L ∘ ψ.symm
  have hs : ContMDiff IF IC ∞ s := hL.comp ψ.symm.contMDiff
  have hsπ : (fun z : C => z.proj) ∘ s = id := by
    funext p
    change (L (ψ.symm p)).proj = p
    exact (congrFun hπ (ψ.symm p)).trans (ψ.apply_symm_apply p)
  have hsIso : Form.pullback (E := F) s (canonicalCotangentForm (E := F) (M := N)) = 0 := by
    funext p
    have hComp := native_pullback_comp (ψ.symm : N → N) L
      (canonicalCotangentForm (E := F) (M := N)) p
      (ψ.symm.contMDiff.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))
    rw [hIsotropic] at hComp
    change Form.pullback (E := F) (L ∘ ψ.symm) canonicalCotangentForm p = 0
    rw [← hComp]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  obtain ⟨μ,hμ,heq,hClosed⟩ := actual_section_dictionary s hs hsπ
  refine ⟨μ,hμ,hClosed.mp hsIso,?_⟩
  funext p
  have h := congrFun heq (ψ p)
  change cotangentSection μ (ψ p) = L (ψ.symm (ψ p)) at h
  rw [ψ.symm_apply_apply] at h
  exact h.symm

omit [FiniteDimensional ℝ F] in
/-- Actual original intersection set is EXACTLY the image of the actual
one-form zero set under the original embedding. No two-zero witness is
given or claimed; this is the exact bridge for the later H1/extrema proof. -/
theorem actual_intersection_zero_set (S T : ClosedSubmanifold F N E M)
    (r : PartialDiffeomorph IC IE C M ∞)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = S.inclusion p)
    (hT : ∀ p, T.inclusion p ∈ r.target)
    (ψ : N ≃ₘ⟮IF,IF⟯ N) (μ : Form F N 1)
    (hGraph : Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
      cotangentSection μ ∘ (ψ : N → N)) :
    range T.inclusion ∩ range S.inclusion = S.inclusion '' {p : N | μ p = 0} := by
  ext x
  constructor
  · rintro ⟨⟨q,rfl⟩,p,hp⟩
    have hOrig : r.symm (S.inclusion p) = zero p := by
      rw [← hFix p]
      exact r.toPartialEquiv.left_inv (hz p)
    have hL : Ch09PartialCotangentProjection.cotangentLift r T.inclusion q = zero p := by
      change r.symm (T.inclusion q) = zero p
      rw [← hp,hOrig]
    have hΓ : cotangentSection μ (ψ q) = zero p := (congrFun hGraph q).symm.trans hL
    have hb : ψ q = p := congrArg (fun z : C => z.proj) hΓ
    rw [hb] at hΓ
    exact ⟨p,(section_zero_iff μ p).mp hΓ,hp⟩
  · rintro ⟨p,hp,rfl⟩
    have hL : Ch09PartialCotangentProjection.cotangentLift r T.inclusion (ψ.symm p) = zero p := by
      have h := congrFun hGraph (ψ.symm p)
      change Ch09PartialCotangentProjection.cotangentLift r T.inclusion (ψ.symm p) =
        cotangentSection μ (ψ (ψ.symm p)) at h
      rw [ψ.apply_symm_apply,(section_zero_iff μ p).mpr hp] at h
      exact h
    have hBack : r (Ch09PartialCotangentProjection.cotangentLift r T.inclusion (ψ.symm p)) =
        T.inclusion (ψ.symm p) := r.toPartialEquiv.right_inv (hT _)
    rw [hL,hFix] at hBack
    exact ⟨⟨ψ.symm p,hBack.symm⟩,mem_range_self p⟩

omit [FiniteDimensional ℝ F] in
/-- A zero of the actual graph one-form corresponds to an actual original
intersection at the SAME base point, with no extra graph witness. -/
theorem actual_zero_iff_intersection (S T : ClosedSubmanifold F N E M)
    (r : PartialDiffeomorph IC IE C M ∞)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = S.inclusion p)
    (hT : ∀ p, T.inclusion p ∈ r.target)
    (ψ : N ≃ₘ⟮IF,IF⟯ N) (μ : Form F N 1)
    (hGraph : Ch09PartialCotangentProjection.cotangentLift r T.inclusion =
      cotangentSection μ ∘ (ψ : N → N)) (p : N) :
    S.inclusion p ∈ range T.inclusion ↔ μ p = 0 := by
  have hSet := actual_intersection_zero_set S T r hz hFix hT ψ μ hGraph
  constructor
  · intro hp
    have h : S.inclusion p ∈ range T.inclusion ∩ range S.inclusion := ⟨hp,mem_range_self p⟩
    rw [hSet] at h
    obtain ⟨q,hq,hqp⟩ := h
    have he : q = p := S.closedEmbedding.2.1 hqp
    exact he ▸ hq
  · intro hp
    have h : S.inclusion p ∈ S.inclusion '' {q : N | μ q = 0} := ⟨p,hp,rfl⟩
    rw [← hSet] at h
    exact h.1

#print axioms section_zero_iff
#print axioms reparametrize_actual_lift
#print axioms actual_intersection_zero_set
#print axioms actual_zero_iff_intersection
end CannasHarness.Smooth.Ch09ActualGraphReparametrization
