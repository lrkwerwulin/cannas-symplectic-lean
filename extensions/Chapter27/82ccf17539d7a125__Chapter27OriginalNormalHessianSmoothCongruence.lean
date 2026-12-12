import CannasHarness.Chapter27ActualLocalSmoothCongruence
import CannasHarness.Chapter27OriginalNondegenerateNormalHessian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27Congruence
open Ch27HaarNormal Ch27MorseFixed Ch27MorseGenerator Ch27OriginalNormalHessian
open CannasHarness.Chapter28CompactFixedTangentAverage
local instance normalBilinearNormedGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance normalBilinearNormedSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
section Normal
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- ACTUAL half normal native Hessian, as an element of the inherited
symmetric-operator space. Its normalization is the true Taylor1/2. -/
def actualHalfNormalHessian (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u) :
    symmetricBilinears (E := actualHaarNormal R hR) :=
  ⟨(1/2 : ℝ) • actualNormalHessian R hR B,fun u v => by
    change (1/2 : ℝ) * B (u : E) (v : E) = (1/2 : ℝ) * B (v : E) (u : E)
    rw [hB]⟩

/-- Genuine nondegeneracy of the exact half-normal Hessian, derived
from the ACTUAL original kernel and actual Haar complement. -/
theorem actualHalfNormalHessian_nondegenerate (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (u : actualHaarNormal R hR)
    (hu : ∀ v : actualHaarNormal R hR,
      (actualHalfNormalHessian R hR B hB :
        actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR →L[ℝ] ℝ) u v = 0) : u = 0 := by
  apply actualNormalHessian_nondegenerate R hR B hB hker u
  intro v
  have h := hu v
  change (1/2 : ℝ) * actualNormalHessian R hR B u v = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)
end Normal

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual local smooth congruence of the TRUE half normal native Hessian
of an ORIGINAL Hamiltonian circle component. Constructs actual chart,
actual Haar kernel, nondegenerate half Hessian and ACTUAL smooth invertible
S(A), with true original Hessian values and exact normalization. No
nondegenerate model/congruence/IFT/metric/CommGroup witness is assumed.
This is still a LINEAR family; an actual nonlinear Morse-Bott coordinate
change and connected levels are not asserted. -/
theorem exists_original_circle_normal_smooth_congruence
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (fun y => μ (e.symm y) X) e.target ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      ∃ hB : ∀ u v : E, B u v = B v u,
      ∃ U : Set (symmetricBilinears (E := actualHaarNormal R hR)), IsOpen U ∧
        actualHalfNormalHessian R hR B hB ∈ U ∧
        ∃ S : symmetricBilinears (E := actualHaarNormal R hR) →
            actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR,
          ContDiffOn ℝ ∞ S U ∧
          S (actualHalfNormalHessian R hR B hB) = ContinuousLinearMap.id ℝ (actualHaarNormal R hR) ∧
          (∀ A ∈ U, ∃ T : actualHaarNormal R hR ≃L[ℝ] actualHaarNormal R hR,
            T.toContinuousLinearMap = S A) ∧
          ∀ A ∈ U, ∀ u v : actualHaarNormal R hR,
            (1/2 : ℝ) * B (S A u : E) (S A v : E) =
              (A : actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR →L[ℝ] ℝ) u v := by
  obtain ⟨hpFix,e,he0,heZ,he,hi,hf,hc,hB,hker,_hND,_hFlat⟩ :=
    exists_original_circle_nondegenerate_normal_hessian ψ w μ hμ hdim X hX p hp
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
  let H := actualHalfNormalHessian R hR B hB
  have hND := actualHalfNormalHessian_nondegenerate R hR B hB hker
  obtain ⟨U,hU,hH,S,hs,h0,hInv,hval⟩ := exists_actual_local_smooth_congruence H hND
  exact ⟨hpFix,e,he0,heZ,he,hi,hf,hc,hB,U,hU,hH,S,hs,h0,hInv,hval⟩

#print axioms exists_original_circle_normal_smooth_congruence
end Original
#print axioms actualHalfNormalHessian
#print axioms actualHalfNormalHessian_nondegenerate
end CannasHarness.Smooth.Ch27Congruence
