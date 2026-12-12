import CannasHarness.Chapter05NativeFirstContactJordanLoop
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual coordinate and interval-domain bridge from the Cannas
product plane to the Euclidean plane used in other Jordan libraries.
This only prepares the precise inputs. No external Jordan theorem or
claim about a bounded domain is introduced into this source. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05JordanEuclideanCoordinateBridge
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

def euclideanCoordinate : Plane ≃ₜ EuclideanPlane :=
  ((Homeomorph.piFinTwo (fun _ : Fin 2 => ℝ)).symm).trans ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm)

private def clipUnit (v : ℝ) : I := projIcc 0 1 zero_le_one v

private theorem clipUnit_of_mem {v : ℝ} (hv : v ∈ I) : clipUnit v = ⟨v,hv⟩ :=
  projIcc_of_mem zero_le_one hv

private theorem clipUnit_continuous : Continuous clipUnit :=
  continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))

def actualEuclideanLoopOnReal {q : Plane} (L : Path q q) (v : ℝ) : EuclideanPlane :=
  euclideanCoordinate (L (clipUnit v))

theorem actual_euclidean_loop_matches_jordan_input {q : Plane} (L : Path q q)
    (hL : InjOn L (Iio (1 : I))) :
    ContinuousOn (actualEuclideanLoopOnReal L) I ∧
    actualEuclideanLoopOnReal L 0 = actualEuclideanLoopOnReal L 1 ∧
    InjOn (actualEuclideanLoopOnReal L) (Ico 0 1) ∧
    actualEuclideanLoopOnReal L '' I = euclideanCoordinate '' range L := by
  refine ⟨(euclideanCoordinate.continuous.comp
    (L.continuous.comp clipUnit_continuous)).continuousOn, ?_, ?_, ?_⟩
  · have h0 : clipUnit 0 = 0 := clipUnit_of_mem zero_mem
    have h1 : clipUnit 1 = 1 := clipUnit_of_mem one_mem
    simp only [actualEuclideanLoopOnReal, h0, h1, L.source, L.target]
  · intro x hx y hy h
    have hxi : x ∈ I := ⟨hx.1,hx.2.le⟩
    have hyi : y ∈ I := ⟨hy.1,hy.2.le⟩
    have hxx : clipUnit x < 1 := by
      rw [clipUnit_of_mem hxi]; exact hx.2
    have hyy : clipUnit y < 1 := by
      rw [clipUnit_of_mem hyi]; exact hy.2
    have he := hL hxx hyy (euclideanCoordinate.injective h)
    rw [clipUnit_of_mem hxi, clipUnit_of_mem hyi] at he
    exact congrArg Subtype.val he
  · ext v
    constructor
    · rintro ⟨s,_,rfl⟩
      exact ⟨L (clipUnit s),mem_range_self _,rfl⟩
    · rintro ⟨x,⟨s,rfl⟩,rfl⟩
      refine ⟨(s : ℝ),s.2,?_⟩
      change euclideanCoordinate (L (clipUnit s)) = euclideanCoordinate (L s)
      rw [clipUnit_of_mem s.2]

theorem actual_euclidean_jordan_embedding (J : C(Circle,Plane)) (hJ : IsClosedEmbedding J) :
    IsClosedEmbedding (fun z : Circle => euclideanCoordinate (J z)) :=
  euclideanCoordinate.isClosedEmbedding.comp hJ

#print axioms actual_euclidean_loop_matches_jordan_input
#print axioms actual_euclidean_jordan_embedding
end CannasHarness.Ch05JordanEuclideanCoordinateBridge
