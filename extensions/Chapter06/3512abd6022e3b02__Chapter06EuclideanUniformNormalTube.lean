import CannasHarness.Chapter06NormalProjectionSubmersion
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06EuclideanUniformNormalTube
open Ch06EuclideanNormalGeometry Ch09GeneralNormalAtlas
variable {E F N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [CompactSpace N] in
/-- A true native whole-zero inverse for the LITERAL Euclidean normal
addition. This does not replace it by an arbitrary tubular map. -/
theorem exists_normal_exp_germ (S : ClosedSubmanifold F N E E) :
    letI := nativeAtlas S euclideanMetric
    ∃ e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S euclideanMetric) E ∞,
      (∀ q : N, orthogonalNormalPoint (S := S) (g := euclideanMetric) q 0 ∈ e.source) ∧
      ∀ n, e n = normalExp S n := by
  letI := nativeAtlas S euclideanMetric
  letI := native_manifold S euclideanMetric
  letI : Nonempty (OrthogonalNormalBundle S euclideanMetric) :=
    ⟨orthogonalNormalPoint (Classical.arbitrary N) 0⟩
  let i₀ : N → OrthogonalNormalBundle S euclideanMetric := fun q => orthogonalNormalPoint q 0
  have hi₀ : Continuous i₀ := by
    have h : Continuous (fun q : N => (q,(⟨S.inclusion q,0⟩ : TangentBundle IE E))) :=
      continuous_id.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
        S.closedEmbedding.1.1.continuous)
    exact h.subtype_mk (fun q => (i₀ q).2)
  obtain ⟨O,hO,hz,hlocal⟩ := Ch09CompactLagrangianTube.exists_open_local_domain
    i₀ (normalExp S) (normalExp_local_zero S)
  have hfunc : normalExp S ∘ i₀ = S.inclusion := funext (normalExp_zero S)
  have hp : IsProperMap (normalExp S ∘ i₀) := by
    rw [hfunc]
    exact isProperMap_iff_isCompact_preimage.mpr
      ⟨S.closedEmbedding.1.1.continuous,fun C hC => S.closedEmbedding.2.2 C hC⟩
  obtain ⟨e,he,_,heq,_⟩ := Ch09GlobalTubularGerm.exists_global_partialDiffeomorph IE IE
    (CompactExhaustion.choice E) i₀ hi₀ (normalExp S) O hO hz hp
      (hfunc ▸ S.closedEmbedding.2.1) hlocal
  exact ⟨e,fun q => he ⟨q,rfl⟩,heq⟩

/-- Compactness makes an ACTUAL original normal zero-neighborhood
contain one uniform Euclidean fiber ball; no uniform radius is assumed. -/
theorem uniform_normal_radius (S : ClosedSubmanifold F N E E)
    (O : Set (OrthogonalNormalBundle S euclideanMetric)) (hO : IsOpen O)
    (hz : ∀ q : N, orthogonalNormalPoint (S := S) (g := euclideanMetric) q 0 ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : OrthogonalNormalBundle S euclideanMetric,
      ‖(show E from n.1.2.snd)‖ < ε → n ∈ O := by
  letI : T2Space N := T2Space.of_injective_continuous S.closedEmbedding.2.1
    S.closedEmbedding.1.1.continuous
  obtain ⟨ρ,hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) IF
    (Ch06ConvexNormalRefinement.admissible_convex S euclideanMetric O)
      (Ch06ConvexNormalRefinement.locally_admissible S euclideanMetric O hO hz)
  obtain ⟨q,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set N)) univ_nonempty ρ.contMDiff.continuous.continuousOn
  have hpos : 0 < ρ q := (hρ q).1
  let ε := Real.sqrt (ρ q)
  have hε : 0 < ε := Real.sqrt_pos.mpr hpos
  have hεsq : ε^2 = ρ q := Real.sq_sqrt hpos.le
  refine ⟨ε,hε,?_⟩
  intro n hn
  let v : orthogonalNormalFiber S euclideanMetric n.1.1 := ⟨(show E from n.1.2.snd),n.2.2⟩
  have hSq : ‖(show E from n.1.2.snd)‖^2 < ρ n.1.1 := by
    calc
      ‖(show E from n.1.2.snd)‖^2 < ε^2 := (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr hn
      _ = ρ q := hεsq
      _ ≤ ρ n.1.1 := hmin (mem_univ _)
  have he : orthogonalNormalPoint n.1.1 v = n :=
    Ch09GeneralNormalTrivialization.normalPoint_eta S euclideanMetric n
  have h : orthogonalNormalPoint n.1.1 v ∈ O := (hρ n.1.1).2 v (by
    rw [normal_lengthSq]
    exact hSq)
  exact he ▸ h

def normalBall (S : ClosedSubmanifold F N E E) (ε : ℝ) :
    Set (OrthogonalNormalBundle S euclideanMetric) :=
  {n | ‖(show E from n.1.2.snd)‖ < ε}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace N] [Nonempty N] in
theorem normalBall_open (S : ClosedSubmanifold F N E E) (ε : ℝ) : IsOpen (normalBall S ε) := by
  have hv : Continuous (fun n : OrthogonalNormalBundle S euclideanMetric =>
      (show E from n.1.2.snd)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E IE).continuous.comp
      (continuous_snd.comp continuous_subtype_val)
  exact isOpen_lt hv.norm continuous_const

/-- A genuine uniform normal-ball diffeomorphism germ for exp(q,v)=q+v.
Identification of its image with the distance neighborhood is proved
separately using actual distance minimizers, not stipulated here. -/
theorem exists_uniform_normal_exp (S : ClosedSubmanifold F N E E) :
    letI := nativeAtlas S euclideanMetric
    ∃ (ε : ℝ), 0 < ε ∧
      ∃ e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S euclideanMetric) E ∞,
        e.source = normalBall S ε ∧ ∀ n, e n = normalExp S n := by
  letI := nativeAtlas S euclideanMetric
  obtain ⟨e,hz,he⟩ := exists_normal_exp_germ S
  obtain ⟨ε,hε,hsub⟩ := uniform_normal_radius S e.source e.open_source hz
  let r := Ch09InjectiveLocalDiffeomorph.restrictPartial IE IE e (normalBall S ε) (normalBall_open S ε)
  have hs : r.source = normalBall S ε := Set.inter_eq_right.mpr hsub
  exact ⟨ε,hε,r,hs,he⟩

#print axioms exists_normal_exp_germ
#print axioms uniform_normal_radius
#print axioms normalBall_open
#print axioms exists_uniform_normal_exp
end CannasHarness.Smooth.Ch06EuclideanUniformNormalTube
