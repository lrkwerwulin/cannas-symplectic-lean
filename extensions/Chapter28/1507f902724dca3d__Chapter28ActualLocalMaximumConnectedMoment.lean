import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Filter Set Topology TopologicalSpace
namespace CannasHarness.Chapter28ActualLocalMaximumConnectedMoment

variable {M : Type} [TopologicalSpace M] (f : M→ℝ)

/-- A closed critical locus on which the genuine local-maximum
property is locally constant makes the ambient locus of true local
maxima closed. This is a topological reduction of the Morse–Bott
sign argument, not an assumption about Hessian signs. -/
theorem actual_local_maximum_locus_closed (C : Set M) (hC : IsClosed C)
    (hMax : ∀ p,IsLocalMax f p→p∈C)
    (hSign : ∀ p∈C,∃ U : Set M,IsOpen U ∧ p∈U ∧
      ∀ q∈U, q∈C→(IsLocalMax f q↔IsLocalMax f p)) :
    IsClosed {p | IsLocalMax f p} := by
  apply isClosed_of_closure_subset
  intro p hp
  have hpC : p∈C := (closure_minimal (fun x hx↦hMax x hx) hC) hp
  obtain ⟨U,hU,hpU,hUU⟩ := hSign p hpC
  obtain ⟨q,hqU,hq⟩ := (mem_closure_iff_nhds.mp hp) U (hU.mem_nhds hpU)
  exact (hUU q hqU (hMax q hq)).mp hq

/-- An attained preconnected true level and the closed native
local-maximum locus promote a local maximum to a global one.
The whole level consists of local maxima, so its lower sublevel
becomes genuinely clopen in the connected original manifold. -/
theorem actual_local_maximum_global_of_preconnected_fiber [PreconnectedSpace M]
    (hf : Continuous f) (hMax : IsClosed {x | IsLocalMax f x}) (p : M)
    (hp : IsLocalMax f p) (hL : IsPreconnected (f ⁻¹' ({f p}:Set ℝ))) :
    ∀ q : M,f q≤f p := by
  let c := f p
  let L := f ⁻¹' ({c}:Set ℝ)
  letI : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  let A : Set L := Subtype.val ⁻¹' {x | IsLocalMax f x}
  let Lower : Set M := {x | f x≤c}
  have hP (x:L) : f x.val=c := mem_singleton_iff.mp x.property
  have hA : A=Subtype.val ⁻¹' interior Lower := by
    ext x
    change IsLocalMax f x.val ↔ x.val∈interior Lower
    rw [mem_interior_iff_mem_nhds]
    change (∀ᶠ q in 𝓝 x.val, f q≤f x.val) ↔ (∀ᶠ q in 𝓝 x.val,f q≤c)
    rw [hP x]
  have hOpen : IsOpen A := hA.symm ▸ isOpen_interior.preimage continuous_subtype_val
  have hClosed : IsClosed A := hMax.preimage continuous_subtype_val
  have hAll : A=univ := (show IsClopen A from ⟨hClosed,hOpen⟩).eq_univ
    ⟨(⟨p,rfl⟩:L),hp⟩
  have hLow : IsOpen Lower := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change f x≤c at hx
    by_cases h : f x=c
    · let x₀ : L := ⟨x,h⟩
      have hx₀ : x₀∈A := hAll.symm ▸ mem_univ x₀
      have hIn : x₀∈Subtype.val ⁻¹' interior Lower := hA ▸ hx₀
      exact mem_interior_iff_mem_nhds.mp hIn
    · have hs : f x<c := lt_of_le_of_ne hx h
      have ho : IsOpen {y:M | f y<c} := isOpen_lt hf continuous_const
      refine mem_of_superset (ho.mem_nhds hs) ?_
      intro y hy
      change f y≤c
      exact le_of_lt hy
  have hCl : IsClopen Lower := ⟨isClosed_le hf continuous_const,hLow⟩
  have hUniv : Lower=univ := hCl.eq_univ ⟨p,(show f p≤c from le_rfl)⟩
  intro q
  change q∈Lower
  rw [hUniv]
  exact mem_univ q

/-- It is enough that the literal ambient upper-approach flag
agrees along the true center level. The closure of the upper
sublevel then avoids that level, so the upper sublevel is clopen. -/
theorem actual_local_maximum_global_of_upper_profile [PreconnectedSpace M]
    (hf : Continuous f) (p : M) (hp : IsLocalMax f p)
    (hSame : ∀ q, f q=f p →
      (q∈closure {x | f p < f x}↔p∈closure {x | f p < f x})) :
    ∀ q : M,f q≤f p := by
  let Up : Set M := {x | f p<f x}
  have hpC : p∉closure Up := by
    intro h
    have hpN : {x | f x≤f p}∈𝓝 p := hp
    obtain ⟨x,hx,hy⟩ := (mem_closure_iff_nhds.mp h) _ hpN
    change f x≤f p at hx
    change f p<f x at hy
    exact (not_lt_of_ge hx) hy
  have hC : IsClosed Up := by
    apply isClosed_of_closure_subset
    intro x hx
    have hc : f p≤f x :=
      closure_minimal (fun y (hy:f p<f y)↦le_of_lt hy) (isClosed_le continuous_const hf) hx
    by_cases he : f x=f p
    · exact (hpC ((hSame x he).mp hx)).elim
    · exact lt_of_le_of_ne hc (Ne.symm he)
  have hO : IsOpen Up := isOpen_lt continuous_const hf
  intro q
  by_contra! hq
  have hU := (show IsClopen Up from ⟨hC,hO⟩).eq_univ ⟨q,hq⟩
  have hP : p∈Up := hU.symm ▸ mem_univ p
  change f p<f p at hP
  exact lt_irrefl _ hP

end CannasHarness.Chapter28ActualLocalMaximumConnectedMoment
