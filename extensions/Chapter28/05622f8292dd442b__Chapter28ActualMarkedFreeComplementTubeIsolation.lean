import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Action.Defs
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
open Set Topology Function
namespace CannasHarness.Chapter28ActualMarkedFreeComplementTubeIsolation

variable {L X M : Type} [Group L] [TopologicalSpace L] [CompactSpace L]
  [TopologicalSpace X] [TopologicalSpace M] [T2Space M] [MulAction L M]

/-- From injectivity on the actual compact complementary orbit and
one product neighborhood at (1,0), obtain a uniform transverse
window with injectivity for ALL complementary angles. The proof
excludes far-away collisions via a compact projection, not a
supplied uniform normal form. This deliberately avoids constructing
the heavy full associated quotient. -/
theorem exists_actualMarkedComplement_uniformInjOn
    (f : L×X→M) (hf : Continuous f)
    (hEqv : ∀ (a b : L) (x : X),f (a*b,x)=a•f (b,x))
    (z : X) (hOrbit : Injective (fun a : L↦f (a,z)))
    (U : Set L) (hU : IsOpen U) (h1 : (1:L)∈U)
    (V : Set X) (hV : IsOpen V) (hz : z∈V)
    (hLocal : InjOn f (U×ˢV)) :
    ∃ W : Set X,IsOpen W ∧ z∈W ∧ W⊆V ∧ InjOn f (univ×ˢW) := by
  let Bad : Set (L×(X×X)) :=
    {p | p.1∉U ∧ f (p.1,p.2.1)=f (1,p.2.2)}
  have hBad : IsClosed Bad := by
    change IsClosed (Prod.fst ⁻¹' Uᶜ ∩
      {p : L×(X×X) | f (p.1,p.2.1)=f (1,p.2.2)})
    exact (hU.isClosed_compl.preimage continuous_fst).inter (isClosed_eq
      (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (hf.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  let D : Set (X×X) := Prod.snd '' Bad
  have hD : IsClosed D := isClosedMap_snd_of_compactSpace Bad hBad
  have hDiag : (z,z)∈Dᶜ := by
    rintro ⟨p,hp,hpZ⟩
    change p.1∉U ∧ f (p.1,p.2.1)=f (1,p.2.2) at hp
    change p.2=(z,z) at hpZ
    have he := hp.2
    rw [hpZ] at he
    have hh : p.1=1 := hOrbit he
    exact hp.1 (hh.symm ▸ h1)
  obtain ⟨W₁,W₂,hW₁,hW₂,hz₁,hz₂,hW⟩ := isOpen_prod_iff.mp hD.isOpen_compl z z hDiag
  let W := (V∩W₁)∩W₂
  refine ⟨W,(hV.inter hW₁).inter hW₂,⟨⟨hz,hz₁⟩,hz₂⟩,fun _ hw↦hw.1.1,?_⟩
  intro a ha b hb he
  have haW : a.2∈W := ha.2
  have hbW : b.2∈W := hb.2
  let k := a.1⁻¹*b.1
  have hC : f (1,a.2)=f (k,b.2) := by
    calc
      f (1,a.2)=f (a.1⁻¹*a.1,a.2) := by rw [inv_mul_cancel]
      _=a.1⁻¹•f a := hEqv a.1⁻¹ a.1 a.2
      _=a.1⁻¹•f b := congrArg (fun x : M↦a.1⁻¹•x) he
      _=f (k,b.2) := (hEqv a.1⁻¹ b.1 b.2).symm
  by_cases hk : k∈U
  · have hp := hLocal (show (1,a.2)∈U×ˢV from ⟨h1,haW.1.1⟩)
      (show (k,b.2)∈U×ˢV from ⟨hk,hbW.1.1⟩) hC
    have hk1 : k=1 := (congrArg Prod.fst hp).symm
    have hg := congrArg (fun g : L↦a.1*g) hk1
    change a.1*(a.1⁻¹*b.1)=a.1*1 at hg
    have hS : a.2=b.2 := @congrArg (L×X) X (1,a.2) (k,b.2) Prod.snd hp
    exact Prod.ext (by simpa [mul_assoc] using hg.symm) hS
  · have hbD : (b.2,a.2)∈D := ⟨(k,b.2,a.2),⟨hk,hC.symm⟩,rfl⟩
    exact False.elim ((hW (show (b.2,a.2)∈W₁×ˢW₂ from ⟨hbW.1.2,haW.2⟩)) hbD)

end CannasHarness.Chapter28ActualMarkedFreeComplementTubeIsolation
