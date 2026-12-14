import CannasHarness.Chapter30ActualTransverseLocalRightInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.Basic

/-! A genuine globally smooth compactly supported section with scalar
derivative exactly a true real bump of the proper scalar moment.
There is no global background metric or supplied flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle IE M

/-- Properness excludes *all* critical points from one whole small closed
moment interval, not just a neighborhood of the reference level. -/
theorem exists_actual_tube_proper_regular_ball (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f) (hP : IsProperMap f)
    (hR : ∀ p : f ⁻¹' {(0:ℝ)},Surjective (actualTubeScalarDerivative (E:=E) f p.val)) :
    ∃ r > (0:ℝ), ∀ x, f x∈closedBall (0:ℝ) r→Surjective (actualTubeScalarDerivative (E:=E) f x) := by
  let W : Set M := {x | Surjective (actualTubeScalarDerivative (E:=E) f x)}
  have hW : IsOpen W := actual_tube_scalar_regular_open f hf
  let U : Set ℝ := (f '' Wᶜ)ᶜ
  have hU : IsOpen U := (hP.isClosedMap _ hW.isClosed_compl).isOpen_compl
  have h0 : (0:ℝ)∈U := by
    rintro ⟨x,hx,hf0⟩
    exact hx (hR ⟨x,hf0⟩)
  obtain ⟨d,hd,hdU⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨d/2,by positivity,?_⟩
  intro x hx
  have hb := hdU (Metric.closedBall_subset_ball (show d/2<d by linarith) hx)
  by_contra h
  exact hb ⟨x,h,rfl⟩

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M]

/-- Actual normalizer and shoulder cutoff for a given proper physical
clock. We glue local right inverses with a genuine smooth partition.
The section may vanish off the compact preimage of a real closed ball. -/
theorem exists_actual_tube_proper_compact_transverse_section (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f) (hP : IsProperMap f)
    (hR : ∀ p : f ⁻¹' {(0:ℝ)},Surjective (actualTubeScalarDerivative (E:=E) f p.val)) :
    ∃ χ : ContDiffBump (0:ℝ), ∃ r > χ.rOut, ∃ V : SmoothVectorField E M,
      (∀ x, actualTubeScalarDerivative (E:=E) f x (V.atPoint x)=χ (f x)) ∧
      (∀ x, f x∉Metric.closedBall (0:ℝ) r→V.atPoint x=0) ∧
      (∀ x, f x∈Metric.closedBall (0:ℝ) r→Surjective (actualTubeScalarDerivative (E:=E) f x)) := by
  classical
  obtain ⟨r,hr,hReg⟩ := exists_actual_tube_proper_regular_ball f hf hP hR
  let χ : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let K := f ⁻¹' Metric.closedBall (0:ℝ) r
  let U := f ⁻¹' Metric.ball (0:ℝ) r
  have hUK : U⊆K := preimage_mono Metric.ball_subset_closedBall
  have hU : IsOpen U := Metric.isOpen_ball.preimage hf.continuous
  let t (x : M) : Set (TangentSpace IE x) :=
    if x∈K then {v | actualTubeScalarDerivative (E:=E) f x v=χ (f x)} else {0}
  have hConv (x : M) : Convex ℝ (t x) := by
    by_cases hx : x∈K
    · dsimp [t]
      rw [if_pos hx]
      exact (convex_singleton (χ (f x))).linear_preimage (actualTubeScalarDerivative (E:=E) f x).toLinearMap
    · rw [show t x={0} from if_neg hx]
      exact convex_singleton _
  have hLoc (x : M) : ∃ W∈𝓝 x, ∃ s : (p:M)→TangentSpace IE p,
      ContMDiffOn IE (IE).tangent ∞ (fun p=>(⟨p,s p⟩:TB)) W ∧ ∀ y∈W,s y∈t y := by
    by_cases hx : f x∈Metric.closedBall (0:ℝ) (χ.rOut)
    · obtain ⟨W,hW,hxW,s,hs,hd⟩ := exists_actual_tube_local_transverse_section f hf x
        (hReg x (Metric.closedBall_subset_closedBall (show χ.rOut≤r by dsimp [χ]; linarith) hx))
      have hxU : x∈U :=
        Metric.closedBall_subset_ball (show χ.rOut<r by dsimp [χ]; linarith) hx
      have hχ : ContMDiff IE IR ∞ (fun y=>χ (f y)) := χ.contDiff.contMDiff.comp hf
      refine ⟨U∩W,(hU.inter hW).mem_nhds ⟨hxU,hxW⟩,
        (fun p=>χ (f p) • s p), hχ.contMDiffOn.smul_section (hs.mono inter_subset_right),?_⟩
      intro y hy
      change _ ∈ if y∈K then _ else _
      rw [if_pos (hUK hy.1)]
      change actualTubeScalarDerivative (E:=E) f y (χ (f y) • s y)=χ (f y)
      rw [map_smul,hd y hy.2,smul_eq_mul,mul_one]
    · let A := (f ⁻¹' Metric.closedBall (0:ℝ) (χ.rOut))ᶜ
      have hA : IsOpen A := (Metric.isClosed_closedBall.preimage hf.continuous).isOpen_compl
      have hz : ContMDiff IE (IE).tangent ∞ (fun p : M=>(⟨p,0⟩:TB)) :=
        Bundle.contMDiff_zeroSection ℝ (TangentSpace IE)
      refine ⟨A,hA.mem_nhds hx,(fun _=>0),hz.contMDiffOn,?_⟩
      intro y hy
      by_cases hyK : y∈K
      · change _ ∈ if y∈K then _ else _
        rw [if_pos hyK]
        change actualTubeScalarDerivative (E:=E) f y 0=χ (f y)
        rw [map_zero,χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))]
      · rw [show t y={0} from if_neg hyK]
        exact mem_singleton _
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local IE
    (TangentSpace IE) t hConv hLoc
  let V : SmoothVectorField E M := ⟨s,s.contMDiff⟩
  refine ⟨χ,r,by dsimp [χ]; linarith,V,?_ ,?_,hReg⟩
  · intro x
    have hh := hs x
    by_cases hx : x∈K
    · change s x ∈ if x∈K then _ else _ at hh
      rw [if_pos hx] at hh
      exact hh
    · rw [show t x={0} from if_neg hx] at hh
      change actualTubeScalarDerivative (E:=E) f x (s x)=χ (f x)
      rw [mem_singleton_iff.mp hh,map_zero]
      have hx' : dist (f x) (0:ℝ)>r := lt_of_not_ge hx
      exact (χ.zero_of_le_dist (by dsimp [χ]; linarith)).symm
  · intro x hx
    have hh := hs x
    rw [show t x={0} from if_neg hx] at hh
    exact hh

#print axioms exists_actual_tube_proper_regular_ball
#print axioms exists_actual_tube_proper_compact_transverse_section
end CannasHarness.Smooth.Ch30ActualTransverseTube
