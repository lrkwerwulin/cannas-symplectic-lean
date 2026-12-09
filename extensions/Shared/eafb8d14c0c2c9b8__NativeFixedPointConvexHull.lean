import CannasHarness.NativeMomentUnrestricted
import CannasHarness.NativeDenseTorusDirections
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Sets.Compacts

set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeFixedPointConvexHull

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentDirectionCoordinates
open Ch27ActualScalarCriticalValues Ch27IntegralPivot Ch27MomentDualCoordinate
open Ch27NativeMomentUnrestricted Ch27NativeDenseTorusDirections

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- The image of the common fixed locus is finite: each of its coordinates
belongs to the finite critical heights of the corresponding genuine scalar
moment component. No isolated fixed-point hypothesis is used. -/
theorem fixedMomentImage_finite (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ → ψ.IsSymplectic w →
      (μ '' {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}).Finite := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ
  let Xi (i : Fin n) : TorusVector n := Pi.single i 1
  let Ti (i : Fin n) : Set ℝ := (fun p : M ↦ μ p (Xi i)) '' {p |
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q (Xi i)) p : E →L[ℝ] ℝ) = 0}
  have hT (i : Fin n) : (Ti i).Finite := actualMomentComponent_finite_criticalValues n ψ w μ hm hψ (Xi i)
  let Q := dualCoordinateEquiv n
  refine ((Set.Finite.pi' hT).preimage Q.injective.injOn).subset ?_
  rintro _ ⟨p,hp,rfl⟩
  intro i
  change μ p (Xi i) ∈ Ti i
  refine ⟨p,?_,rfl⟩
  apply (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm (Xi i) p).2
  exact fun g _ ↦ hp g

/-- The maximum of any dense one-parameter scalar moment component is
attained at a point fixed by the full original torus. -/
theorem dense_direction_exists_fixed_maximum [Nonempty M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ →
      ∀ X : TorusVector n, DenseRange (periodOneTorusOneParameter X) →
      ∃ p : M, (∀ g : PeriodOneGroup n, ψ.action g p = p) ∧ ∀ q : M, μ q X ≤ μ p X := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X hX
  let H : M → ℝ := fun q ↦ μ q X
  let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := ev.contDiff.contMDiff.comp hm.smooth
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hH.continuous.continuousOn
  have hp' (q : M) : H q ≤ H p := hp (mem_univ q)
  refine ⟨p,?_,hp'⟩
  let κ := chartAt E p
  let h : E → ℝ := H ∘ κ.symm
  have hcenter : h (κ p) = H p := congrArg H (κ.left_inv (mem_chart_source E p))
  have hmax : IsLocalMax h (κ p) :=
    Filter.Eventually.of_forall fun a ↦ (hp' (κ.symm a)).trans_eq hcenter.symm
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p
  have hder : HasFDerivAt h L (κ p) :=
    hasFDerivAt_in_chart_of_mdifferentiable (hH.mdifferentiableAt (by simp))
  have hz : L = 0 := hmax.hasFDerivAt_eq_zero hder
  have hfix := (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).1 hz
  rw [hX.closure_eq] at hfix
  exact fun g ↦ hfix g (mem_univ g)

variable [PreconnectedSpace M] [BaireSpace M]

/-- The last conclusion of Theorem 27.1: the full image is the convex hull
of the actual common fixed-point moment values, including non-effective
actions. -/
theorem actualMomentMap_fixed_convexHull (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ → ψ.IsSymplectic w →
      range μ = convexHull ℝ (μ '' {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ
  let W := TorusVector n →L[ℝ] ℝ
  let S : Set W := μ '' {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}
  have hSf : S.Finite := fixedMomentImage_finite n ψ w μ hm hψ
  have hclosed : IsClosed (convexHull ℝ S) := (hSf.isCompact_convexHull ℝ).isClosed
  have hconv := (actualMomentMap_connectedFibers_convex n ψ w μ hm hψ).2
  refine subset_antisymm ?_ (convexHull_min (image_subset_range _ _) hconv)
  rintro _ ⟨p,rfl⟩
  letI : Nonempty M := ⟨p⟩
  by_contra hp
  obtain ⟨l,a,hsmall,ha⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hclosed hp
  let e : Module.Dual ℝ (TorusVector n) ≃ₗ[ℝ] W := LinearMap.toContinuousLinearMap
  let l' : Module.Dual ℝ (Module.Dual ℝ (TorusVector n)) := l.toLinearMap.comp e.toLinearMap
  let X := (Module.evalEquiv ℝ (TorusVector n)).symm l'
  have hx (b : W) : b X = l b := by
    have h := Module.apply_evalEquiv_symm_apply ℝ (TorusVector n) (e.symm b) l'
    have h' : b X = l (e (e.symm b)) := h
    rwa [e.apply_symm_apply] at h'
  let U : Set (TorusVector n) := ⋂ b ∈ S, {v | b v < μ p v}
  have hU : IsOpen U := hSf.isOpen_biInter (fun b _ ↦ isOpen_lt b.continuous (μ p).continuous)
  have hX : X ∈ U := by
    refine mem_iInter₂.mpr fun b hb ↦ ?_
    change b X < μ p X
    rw [hx, hx]
    exact (hsmall b (subset_convexHull ℝ S hb)).trans ha
  obtain ⟨Y,hY,hyU⟩ := (dense_torusOneParameter_directions n).exists_mem_open hU ⟨X,hX⟩
  obtain ⟨q,hq,hmq⟩ := dense_direction_exists_fixed_maximum n ψ w μ hm Y hY
  have hlt := mem_iInter₂.mp hyU (μ q) ⟨q,hq,rfl⟩
  exact not_lt_of_ge (hmq p) hlt

theorem periodOneTorus_connectedSpace (n : ℕ) : ConnectedSpace (PeriodOneGroup n) := by
  let q : TorusVector n → PeriodOneGroup n :=
    fun x ↦ Multiplicative.ofAdd (Ch27IntegerTorus.quotientCoordinates x)
  have hq : Continuous q := (Ch27IntegerTorus.quotientCoordinates_isOpenQuotientMap n).continuous
  have hs : Surjective q := fun g ↦ by
    obtain ⟨x,hx⟩ := (Ch27IntegerTorus.quotientCoordinates_isOpenQuotientMap n).surjective g.toAdd
    exact ⟨x, by simp only [q,hx,ofAdd_toAdd]⟩
  exact hs.connectedSpace hq

omit [PreconnectedSpace M] [BaireSpace M] in
private theorem compactModelBaire : BaireSpace M := by
  classical
  constructor
  intro U ho hd
  rw [dense_iff_inter_open]
  intro W hW hn
  obtain ⟨K₀,h₀⟩ := hW.exists_positiveCompacts_closure_subset hn
  have next (m : ℕ) (K : PositiveCompacts M) :
      ∃ L : PositiveCompacts M, closure (L : Set M) ⊆ interior K ∩ U m :=
    (isOpen_interior.inter (ho m)).exists_positiveCompacts_closure_subset
      ((hd m).inter_open_nonempty _ isOpen_interior K.interior_nonempty)
  choose K' hK' using next
  let K : ℕ → PositiveCompacts M := Nat.rec K₀ K'
  have hs (m : ℕ) : closure (K (m+1)).carrier ⊆ interior (K m).carrier ∩ U m := by
    change closure (K' m (K m)).carrier ⊆ interior (K m).carrier ∩ U m
    exact hK' m (K m)
  have hh (m : ℕ) : closure (K (m+1)).carrier ⊆ closure (K m).carrier :=
    (hs m).trans (inter_subset_left.trans (interior_subset.trans subset_closure))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ closure (K m).carrier) hh (fun m ↦ (K m).nonempty.closure)
    (K 0).isCompact.closure (fun _ ↦ isClosed_closure)
  exact ⟨x, h₀ (mem_iInter.mp hx 0),
    mem_iInter.mpr (fun m ↦ (hs m (mem_iInter.mp hx (m+1))).2)⟩

omit [PreconnectedSpace M] [BaireSpace M] in
/-- All three conclusions of Theorem 27.1, on the exact implemented
period-one torus rather than an abstract compact Lie group. -/
theorem actualPeriodOneTorus_convexity_theorem [ConnectedSpace M] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    letI := periodOneTorus_connectedSpace n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), torusConvexityStatement ψ w μ := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  letI := periodOneTorus_connectedSpace n
  haveI : BaireSpace M := compactModelBaire
  intro ψ w μ hψ hm
  have h := actualMomentMap_connectedFibers_convex n ψ w μ hm hψ
  exact ⟨h.1,h.2,actualMomentMap_fixed_convexHull n ψ w μ hm hψ⟩

end CannasHarness.Smooth.Ch27NativeFixedPointConvexHull
