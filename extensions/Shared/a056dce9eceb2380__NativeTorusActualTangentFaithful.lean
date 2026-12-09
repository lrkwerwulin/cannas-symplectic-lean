import CannasHarness.NativeTorusSubgroupTorsion
import CannasHarness.NativeTorsionTangentKernel

open Set Bundle
open scoped Manifold
noncomputable section

namespace CannasHarness.NativeDelzant
abbrev UnitTorus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [PreconnectedSpace M]
    [IsManifold (𝓘(ℝ, E)) 1 M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M]
    [FaithfulSMul (Multiplicative (UnitTorus n)) M]

/-- Faithfulness on the actual tangent fiber at a fixed point, once
continuity in the torus parameter of that tangent action is supplied. -/
theorem torus_tangent_fiber_action_injective {x : M}
    (hs : ∀ t : UnitTorus n, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1
      (fun y : M => Multiplicative.ofAdd t • y))
    (hc : ∀ v : TangentSpace (𝓘(ℝ, E)) x,
      Continuous (fun t : UnitTorus n =>
        tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => Multiplicative.ofAdd t • y)
          (⟨x,v⟩ : TangentBundle (𝓘(ℝ, E)) M))) :
    Function.Injective (fun t : UnitTorus n => fun v : TangentSpace (𝓘(ℝ, E)) x =>
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => Multiplicative.ofAdd t • y)
        (⟨x,v⟩ : TangentBundle (𝓘(ℝ, E)) M)) := by
  let I := 𝓘(ℝ, E)
  let P := TangentBundle I M
  let D (t : UnitTorus n) : P → P :=
    tangentMap I I (fun y : M => Multiplicative.ofAdd t • y)
  have h0 : D 0 = id := by
    have he : (fun y : M => Multiplicative.ofAdd (0 : UnitTorus n) • y) = id := by
      funext y; exact one_smul (Multiplicative (UnitTorus n)) y
    change tangentMap I I (fun y : M => Multiplicative.ofAdd (0 : UnitTorus n) • y) = id
    rw [he, tangentMap_id]
  have hd (s t : UnitTorus n) : D (s+t) = D s ∘ D t := by
    have hm : (fun y : M => Multiplicative.ofAdd (s+t) • y) =
        (fun y : M => Multiplicative.ofAdd s • y) ∘
          (fun y : M => Multiplicative.ofAdd t • y) :=
      funext fun y => mul_smul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) y
    change tangentMap I I (fun y : M => Multiplicative.ofAdd (s+t) • y) = _
    rw [hm, tangentMap_comp ((hs s).mdifferentiable one_ne_zero)
      ((hs t).mdifferentiable one_ne_zero)]
  let K : AddSubgroup (UnitTorus n) :=
    { carrier := {t | ∀ v : TangentSpace I x, D t ⟨x,v⟩ = ⟨x,v⟩ }
      zero_mem' := fun v => congrFun h0 _
      add_mem' := by
        intro s t hₛ hₜ v
        change D (s+t) ⟨x,v⟩ = ⟨x,v⟩
        rw [hd, Function.comp_apply, hₜ v, hₛ v]
      neg_mem' := by
        intro t ht v
        change D (-t) ⟨x,v⟩ = ⟨x,v⟩
        have hdt := congrFun (hd (-t) t) (⟨x,v⟩ : P)
        rw [neg_add_cancel, h0, id_eq, Function.comp_apply, ht v] at hdt
        exact hdt.symm }
  letI : T2Space P := tangent_totalSpace_t2 (I := I)
  have he : (K : Set (UnitTorus n)) =
      ⋂ v : TangentSpace I x, {t | D t ⟨x,v⟩ = (⟨x,v⟩ : P)} := by
    ext t
    change (∀ v : TangentSpace I x, D t ⟨x,v⟩ = (⟨x,v⟩ : P)) ↔ _
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  have hk : IsClosed (K : Set (UnitTorus n)) := by
    rw [he]
    exact isClosed_iInter fun v => isClosed_eq (hc v) continuous_const
  have hk0 : ∀ t ∈ K, t = 0 := by
    by_contra! h
    obtain ⟨w,hw,ne,hord⟩ := closedSubgroupHasTorsion_fin_torus n K hk h
    have hg : IsOfFinOrder (Multiplicative.ofAdd w) := by exact hord
    have ho := eq_one_of_finiteOrder_trivial_tangent_action
      (fun g : Multiplicative (UnitTorus n) => hs g.toAdd) (Multiplicative.ofAdd w) hg hw
    exact ne (congrArg Multiplicative.toAdd ho)
  intro s t h
  have hmem : -t+s ∈ K := by
    intro v
    rw [hd, Function.comp_apply, show D s ⟨x,v⟩ = D t ⟨x,v⟩ from congrFun h v]
    change (D (-t) ∘ D t) (⟨x,v⟩ : P) = ⟨x,v⟩
    rw [← hd, neg_add_cancel, h0]
    rfl
  exact (neg_add_eq_zero.mp (hk0 (-t+s) hmem)).symm

end CannasHarness.NativeDelzant
