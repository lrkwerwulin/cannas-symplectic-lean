import CannasHarness.Chapter09LocalTubeNoExtraIntersections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace CannasLocalTubularIndependentGate
open CannasHarness.Smooth
open Ch09LocalTubeContraction Ch09LocalTubeNoExtraIntersections
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_original_no_extra_witness (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ U : Set N, IsOpen U ∧ p∈U ∧ ∃ r : ℝ, 0<r ∧
        ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
          e.source=U×ˢball (0:C) r ∧
          (∀ q∈U,e (q,0)=S.inclusion q) ∧
          (∀ q : N,S.inclusion q∈e.target↔q∈U) ∧
          ContMDiffOn IE IF ∞ (retract C e) e.target ∧
          ContMDiffOn ((IR).prod IE) IE ∞ (radial C e) (Icc (0:ℝ) 1×ˢe.target) ∧
          MapsTo (radial C e) (Icc (0:ℝ) 1×ˢe.target) e.target ∧
          (∀ m∈e.target,radial C e (0,m)=S.inclusion (retract C e m)) ∧
          (∀ m∈e.target,radial C e (1,m)=m) ∧
          (∀ q∈U,retract C e (S.inclusion q)=q) ∧
          (∀ (t : ℝ) (q : N),q∈U→ radial C e (t,S.inclusion q)=S.inclusion q) := by
  exact exists_exact_local_tube_contraction S p


omit [T2Space M] in
theorem raw_literal_coordinate_formula (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
        (p,0)∈e.source ∧ (∀ q : N,(q,0)∈e.source→e (q,0)=S.inclusion q) ∧
          ∀ z∈e.source,
            e z=(chartAt E (S.inclusion p)).symm
              ((chartAt E (S.inclusion p)) (S.inclusion z.1)+(z.2:E)) := by
  exact Ch09NativeLocalTubular.exists_local_tubular_coordinates S p


theorem raw_target_intersection (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E) (U : Set N) (r : ℝ)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      IsOpen U ∧ p∈U ∧ 0<r ∧ e.source=U×ˢball (0:C) r ∧
        e.target∩range S.inclusion=S.inclusion '' U := by
  obtain ⟨C,_,U,hU,hp,r,hr,e,hs,_,hc⟩ := exists_exact_local_tube S p
  refine ⟨C,U,r,e,hU,hp,hr,hs,?_⟩
  ext m
  constructor
  · rintro ⟨hm,q,rfl⟩
    exact ⟨q,(hc q).mp hm,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(hc q).mpr hq,q,rfl⟩

theorem raw_native_inverse_center (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      (p,0)∈e.source ∧ S.inclusion p∈e.target ∧ e.symm (S.inclusion p)=(p,0) := by
  obtain ⟨C,_,U,_,hp,r,hr,e,hs,hz,hc⟩ := exists_exact_local_tube S p
  have hp0 : (p,(0:C))∈e.source := hs ▸ ⟨hp,Metric.mem_ball_self hr⟩
  refine ⟨C,e,hp0,(hc p).mpr hp,?_⟩
  rw [← hz p hp]
  exact e.toOpenPartialHomeomorph.left_inv hp0

theorem raw_inverse_fills_actual_source (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E) (U : Set N) (r : ℝ)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      IsOpen U ∧ p∈U ∧ 0<r ∧ e.source=U×ˢball (0:C) r ∧
        ∀ m∈e.target,∃ q∈U,∃ v∈ball (0:C) r,e (q,v)=m := by
  obtain ⟨C,_,U,hU,hp,r,hr,e,hs,_,_⟩ := exists_exact_local_tube S p
  refine ⟨C,U,r,e,hU,hp,hr,hs,?_⟩
  intro m hm
  have hx := e.toOpenPartialHomeomorph.map_target hm
  change e.symm m∈e.source at hx
  rw [hs] at hx
  exact ⟨(e.symm m).1,hx.1,(e.symm m).2,hx.2,e.toOpenPartialHomeomorph.right_inv hm⟩

theorem raw_retract_into_original_base (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E) (U : Set N)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      IsOpen U ∧ p∈U ∧ ContMDiffOn IE IF ∞ (retract C e) e.target ∧
        ∀ m∈e.target,retract C e m∈U := by
  obtain ⟨C,_,U,hU,hp,r,_,e,hs,_,_⟩ := exists_exact_local_tube S p
  refine ⟨C,U,e,hU,hp,retract_smooth C e,?_⟩
  intro m hm
  have hx := e.toOpenPartialHomeomorph.map_target hm
  change e.symm m∈e.source at hx
  rw [hs] at hx
  exact hx.1

theorem raw_convex_native_fibers (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E) (U : Set N)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      p∈U ∧ ∀ q∈U,Convex ℝ {v : C | (q,v)∈e.source} := by
  obtain ⟨C,_,U,_,hp,r,_,e,hs,_,_⟩ := exists_exact_local_tube S p
  refine ⟨C,U,e,hp,?_⟩
  intro q hq
  have hset : {v : C | (q,v)∈e.source}=ball (0:C) r := by
    ext v
    simp only [hs,mem_setOf_eq,mem_prod,hq,true_and]
  rw [hset]
  exact convex_ball (0:C) r

theorem raw_closed_strip_and_all_time_fixing (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ (C : Submodule ℝ E) (U : Set N)
      (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞),
      p∈U ∧
      ContMDiffOn ((IR).prod IE) IE ∞ (radial C e) (Icc (0:ℝ) 1×ˢe.target) ∧
      MapsTo (radial C e) (Icc (0:ℝ) 1×ˢe.target) e.target ∧
      (∀ m∈e.target,radial C e (0,m)=S.inclusion (retract C e m)) ∧
      (∀ m∈e.target,radial C e (1,m)=m) ∧
      (∀ (t : ℝ) (q : N),q∈U → radial C e (t,S.inclusion q)=S.inclusion q) := by
  obtain ⟨C,_,U,_,hp,r,_,e,_,_,_,_,hsm,hm,h0,h1,_,hfixed⟩ :=
    exists_exact_local_tube_contraction S p
  exact ⟨C,U,e,hp,hsm,hm,h0,h1,hfixed⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem raw_actual_embedding_derivative (S : ClosedSubmanifold F N E M) (p : N) :
    HasFDerivAt (Ch09ImmersionChartData.coordinate S p)
      (show F→L[ℝ] E from mfderiv IF IE S.inclusion p) ((chartAt F p) p) ∧
      Function.Injective
        (fderiv ℝ (Ch09ImmersionChartData.coordinate S p) ((chartAt F p) p)) :=
  ⟨Ch09ImmersionChartData.coordinate_hasFDerivAt S p,
    Ch09ImmersionChartData.coordinate_derivative_injective S p⟩

/-- Codimension zero is not silently excluded. -/
def identitySubmanifold : ClosedSubmanifold ℝ ℝ ℝ ℝ where
  inclusion := id
  closedEmbedding := ⟨⟨contMDiff_id,fun p=>by rw [mfderiv_id]; intro x y h; exact h⟩,
    Function.injective_id,fun K hK=>by simpa using hK⟩

theorem raw_codimension_zero :
    ∃ C : Submodule ℝ ℝ, ∃ U : Set ℝ, IsOpen U ∧ (0:ℝ)∈U ∧
      ∃ r : ℝ, 0<r ∧
      ∃ e : PartialDiffeomorph ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,C)) 𝓘(ℝ,ℝ) (ℝ×C) ℝ ∞,
        e.source=U×ˢball (0:C) r ∧
        (∀ q∈U,e (q,0)=q) ∧ (∀ q : ℝ,q∈e.target↔q∈U) := by
  obtain ⟨C,_,U,hU,hp,r,hr,e,hs,hz,hc⟩ := exists_exact_local_tube identitySubmanifold 0
  exact ⟨C,U,hU,hp,r,hr,e,hs,hz,hc⟩

#print axioms raw_original_no_extra_witness
#print axioms raw_literal_coordinate_formula
#print axioms raw_target_intersection
#print axioms raw_native_inverse_center
#print axioms raw_inverse_fills_actual_source
#print axioms raw_retract_into_original_base
#print axioms raw_convex_native_fibers
#print axioms raw_closed_strip_and_all_time_fixing
#print axioms raw_actual_embedding_derivative
#print axioms raw_codimension_zero
end CannasLocalTubularIndependentGate
