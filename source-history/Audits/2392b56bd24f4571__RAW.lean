import CannasHarness.HW03ActualNativeLiouvilleClockCommutes

/-! Independent statement check in the literal book sign and on
the actual native tangent and open clock domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology

namespace Audit.HW03ActualExactLiouville
open CannasHarness.Smooth.HW03ActualExactLiouville
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "DG" => (M ≃ₘ⟮IE,IE⟯ M)

omit [T2Space M] in
theorem raw_unique_smooth_negative_generator (S : BookExactSymplecticData (E := E) (M := M)) :
    ∃! V : (x : M) → TangentSpace IE x,
      ContMDiff IE (𝓘(ℝ,E).tangent) ∞
        (fun x => (⟨x,V x⟩ : TangentBundle IE M)) ∧
      ∀ (x : M) (u : TangentSpace IE x), S.omega x ![V x,u] = -S.alpha x u := by
  refine ⟨bookNativeLiouville S.omega S.alpha,
    ⟨bookNativeLiouville_section_smooth S,?_⟩,?_⟩
  · intro x u
    exact bookLiouvilleVector_contraction (S.omega x) (S.nondegenerate x) (S.alpha x) u
  · intro W hW
    funext x
    exact bookLiouvilleVector_unique (S.omega x) (S.nondegenerate x) (S.alpha x) (W x) (hW.2 x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem raw_actual_signed_pushforward (S : BookExactSymplecticData (E := E) (M := M)) (g : DG)
    (hΩ : ∀ (x : M) (u v : TangentSpace IE x),
      S.omega (g x) ![mfderiv IE IE g x u,mfderiv IE IE g x v] = S.omega x ![u,v])
    (hα : ∀ (x : M) (u : TangentSpace IE x), S.alpha (g x) (mfderiv IE IE g x u) = S.alpha x u)
    (x : M) :
    mfderiv IE IE g x (bookNativeLiouville S.omega S.alpha x) =
      bookNativeLiouville S.omega S.alpha (g x) :=
  bookNativeLiouville_preserved S.omega S.alpha S.nondegenerate g hΩ hα x

theorem raw_true_local_flow_commutation (S : BookExactSymplecticData (E := E) (M := M)) (g : DG)
    (hΩ : ∀ (x : M) (u v : TangentSpace IE x),
      S.omega (g x) ![mfderiv IE IE g x u,mfderiv IE IE g x v] = S.omega x ![u,v])
    (hα : ∀ (x : M) (u : TangentSpace IE x), S.alpha (g x) (mfderiv IE IE g x u) = S.alpha x u)
    (P : ℝ → M → M) (I : M → Set ℝ) (hI : ∀ x, IsOpen (I x))
    (hc : ∀ x, Convex ℝ (I x)) (h0 : ∀ x, (0 : ℝ) ∈ I x)
    (hs : ∀ x, P 0 x = x)
    (hode : ∀ (x : M) (t : ℝ), t ∈ I x →
      HasMFDerivAt IR IE (fun s => P s x) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (bookNativeLiouville S.omega S.alpha (P t x) : E)))
    (x : M) (t : ℝ) (ht : t ∈ I x ∩ I (g x)) : g (P t x) = P t (g x) :=
  bookNativeLiouville_local_family_commutes S g hΩ hα P I hI hc h0 hs hode x ht

#print axioms raw_unique_smooth_negative_generator
#print axioms raw_actual_signed_pushforward
#print axioms raw_true_local_flow_commutation
end Audit.HW03ActualExactLiouville
