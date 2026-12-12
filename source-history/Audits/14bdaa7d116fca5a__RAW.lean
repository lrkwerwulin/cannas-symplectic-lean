import CannasHarness.Chapter06ActualNoncompactNormalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent surface gate: actual Euclidean space, actual closest points,
literal maps, open sets, ambient smooth embedded normal disk and decay. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.HW05_03_RAW
open Ch06ClosedEuclideanProjection Ch06NoncompactTrueNormalTube
  Ch06ActualNoncompactNormalDiffeomorph Chapter07ActualCompactNearestRetraction
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {k n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Eu k) X]
  [IsManifold 𝓘(ℝ,Eu k) ∞ X]
local notation "IX" => 𝓘(ℝ,Eu k)
local notation "IE" => 𝓘(ℝ,Eu n)

/-- The exercise with its native numerical ambient dimension and the original
nearest-point diagram, with no supplied tubular neighborhood or projection. -/
theorem raw_noncompact_euclidean_normal_exponential
    (e : X→Eu n) (he : ContMDiff IX IE ∞ e) (hEmb : IsClosedEmbedding e)
    (hImm : ∀ x, Injective (mfderiv IX IE e x))
    (hnc : ¬ IsCompact (univ : Set X)) :
    ∃ D : VariableNormalTubeData (F:=Eu k) e,
      letI := actualNormalDiskChartedSpace D
      IsManifold IE ∞ (Tube D) ∧
      Continuous D.radius ∧ (∀ x, 0<D.radius x) ∧
      (∀ η > (0:ℝ), ∃ R : ℝ, 0<R ∧ ∀ x, R≤‖e x‖ → D.radius x<η) ∧
      IsOpen (openNormalRadius (F:=Eu k) e D.radius) ∧
      range e ⊆ (D.U : Set (Eu n)) ∧
      (∀ q : Eu n, q∈(D.U : Set (Eu n)) ↔
        ∃ x, (∀ y, dist q (e x) ≤ dist q (e y)) ∧ ‖q-e x‖<D.radius x) ∧
      IsEmbedding (diskInclusion (F:=Eu k) (e:=e) (ε:=D.radius)) ∧
      ContMDiff IE (ModelWithCorners.prod IX IE) ∞
        (diskInclusion (F:=Eu k) (e:=e) (ε:=D.radius)) ∧
      (∀ x : Tube D, Injective (mfderiv IE (ModelWithCorners.prod IX IE)
        (diskInclusion (F:=Eu k) (e:=e) (ε:=D.radius)) x)) ∧
      ∃ d : Diffeomorph IE IE (Tube D) D.U ∞,
        (∀ x, (d x).val = e (diskInclusion x).1+(diskInclusion x).2) ∧
        (∀ q : D.U, diskInclusion (d.symm q) = (D.π q.val, q.val-e (D.π q.val))) ∧
        (∀ x, D.π (d x).val = (diskInclusion x).1) ∧
        (∀ q : D.U, ∀ x, (∀ y, dist q.val (e x)≤dist q.val (e y)) ↔
          x=(diskInclusion (d.symm q)).1) := by
  obtain ⟨D,d,hf,hi,hm⟩ :=
    homework_5_3_actual_noncompact_euclidean_normal_exponential e he hEmb hImm hnc
  letI := actualNormalDiskChartedSpace D
  have hd := actual_normal_disk_manifold D
  obtain ⟨hSE,hCS,hInj⟩ := normalDisk_ambient_embedded_smooth D
  refine ⟨D,hd,D.radius_continuous,D.radius_positive,D.radius_decay,
    openNormalRadius_isOpen e D.radius D.radius_continuous,D.contains_base,
    D.target_iff_actual_nearest,hSE,hCS,hInj,d,hf,hi,?_,hm⟩
  intro x
  have h := congrArg Prod.fst (hi (d x))
  change (diskInclusion (d.symm (d x))).1 = D.π (d x).val at h
  rw [d.symm_apply_apply] at h
  exact h.symm

theorem raw_all_smaller_positive_radii
    (e : X→Eu n) (he : ContMDiff IX IE ∞ e) (hEmb : IsClosedEmbedding e)
    (hImm : ∀ x, Injective (mfderiv IX IE e x)) (x₀ : X) :
    ∃ ε₀ : X→ℝ, Continuous ε₀ ∧ (∀ x,0<ε₀ x) ∧
      (∀ η > (0:ℝ), ∃ R : ℝ, 0<R ∧ ∀ x,R≤‖e x‖ → ε₀ x<η) ∧
      ∀ ε : X→ℝ, Continuous ε → (∀ x,0<ε x) → (∀ x,ε x≤ε₀ x) →
        ∃ D : VariableNormalTubeData (F:=Eu k) e, D.radius=ε ∧
          letI := actualNormalDiskChartedSpace D
          ∃ d : Diffeomorph IE IE (Tube D) D.U ∞,
            (∀ x, (d x).val=e (diskInclusion x).1+(diskInclusion x).2) ∧
            (∀ q : D.U, IsNearest e q.val (diskInclusion (d.symm q)).1) := by
  obtain ⟨ε₀,hc,hp,hd,ht⟩ := exists_decay_bound_for_true_variable_normal_tubes he hEmb hImm x₀
  refine ⟨ε₀,hc,hp,hd,?_⟩
  intro ε hε hpε hl
  obtain ⟨D,hr⟩ := ht ε hε hpε hl
  letI := actualNormalDiskChartedSpace D
  let d := actualVariableNormalDiffeomorph D
  refine ⟨D,hr,d,actual_variable_diffeomorphism_is_literal D,?_⟩
  intro q
  apply (D.π_is_nearest q.val q.property _).2
  exact congrArg Prod.fst (actual_variable_diffeomorphism_inverse_projection D q)

#print axioms raw_noncompact_euclidean_normal_exponential
#print axioms raw_all_smaller_positive_radii
end CannasHarness.HW05_03_RAW
