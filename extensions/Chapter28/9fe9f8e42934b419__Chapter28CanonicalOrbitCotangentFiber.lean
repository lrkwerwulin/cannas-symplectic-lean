import CannasHarness.NativeOrbitPairing
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The cotangent/symplectic-slice tangent model from the actual
symplectic perfect pairing. No arbitrary identification with a dual,
closed associated form, connection, or nonlinear normal form is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.NativeOrbitPairing
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Canonical transverse dual coordinate t↦(l↦B(l,t)), derived from the
exact old perfect pairing and double-dual evaluation, not a basis choice. -/
def transverseDual (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal L)) : T ≃ₗ[ℝ] Module.Dual ℝ L :=
  (Module.evalEquiv ℝ T).trans (perfectPairing B hn L T hT).dualMap

/-- Sign convention fixed literally: dual coordinate is B(l,t), not B(t,l). -/
theorem transverseDual_apply (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal L)) (t : T) (l : L) :
    transverseDual B hn L T hT t l = B l.val t.val := rfl

/-- Exact linear map (l,alpha,w)↦l+t(alpha)+w. -/
def canonicalTangentMap (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L W T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal L)) :
    ((L × Module.Dual ℝ L) × W) →ₗ[ℝ] V where
  toFun x := x.1.1.val + (transverseDual B hn L T hT).symm x.1.2 + x.2.val
  map_add' x y := by simp; abel
  map_smul' r x := by simp [smul_add]

/-- Bijectivity is derived from the actual L⊕W=L^omega and T complement,
not a supplied canonical coordinate equivalence. -/
theorem canonicalTangentMap_bijective (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L W T : Submodule ℝ V) (hLW : L ⊔ W = B.orthogonal L) (hDis : Disjoint L W)
    (hT : IsCompl T (B.orthogonal L)) : Bijective (canonicalTangentMap B hn L W T hT) := by
  let P := transverseDual B hn L T hT
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    have hz : x.1.1.val + (P.symm x.1.2).val + x.2.val = 0 := LinearMap.mem_ker.mp hx
    have hk : x.1.1.val + x.2.val ∈ B.orthogonal L := by
      rw [← hLW]
      exact Submodule.add_mem_sup x.1.1.property x.2.property
    have htEq : (P.symm x.1.2).val = -(x.1.1.val + x.2.val) := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        (P.symm x.1.2).val + (x.1.1.val + x.2.val) = x.1.1.val + (P.symm x.1.2).val + x.2.val := by abel
        _ = 0 := hz
    have htK : (P.symm x.1.2).val ∈ B.orthogonal L := htEq.symm ▸ (B.orthogonal L).neg_mem hk
    have ht0 : (P.symm x.1.2).val = 0 :=
      Submodule.disjoint_def.mp hT.disjoint _ (P.symm x.1.2).property htK
    have hs : x.1.1.val + x.2.val = 0 := by simpa only [ht0,add_zero] using hz
    have hlW : x.1.1.val ∈ W := (eq_neg_iff_add_eq_zero.mpr hs).symm ▸ W.neg_mem x.2.property
    have hl0 : x.1.1.val = 0 := Submodule.disjoint_def.mp hDis _ x.1.1.property hlW
    have hw0 : x.2.val = 0 := by simpa only [hl0,zero_add] using hs
    have hα0 : x.1.2 = 0 := by
      have ht : P.symm x.1.2 = 0 := Subtype.ext ht0
      have h := congrArg P ht
      simpa only [P.apply_symm_apply,map_zero] using h
    exact Prod.ext (Prod.ext (Subtype.ext hl0) hα0) (Subtype.ext hw0)
  · intro v
    obtain ⟨t,k,ht,hk,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hT.codisjoint v
    rw [← hLW] at hk
    obtain ⟨l,hl,w,hw,rfl⟩ := Submodule.mem_sup.mp hk
    refine ⟨((⟨l,hl⟩,P ⟨t,ht⟩),⟨w,hw⟩),?_⟩
    change l + (P.symm (P ⟨t,ht⟩)).val + w = t + (l+w)
    rw [P.symm_apply_apply]
    abel

/-- Actual canonical tangent isomorphism; forward map is the literal
native tangent sum built out of the symplectic dual coordinate. -/
def canonicalTangentEquiv (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L W T : Submodule ℝ V) (hLW : L ⊔ W = B.orthogonal L) (hDis : Disjoint L W)
    (hT : IsCompl T (B.orthogonal L)) : ((L × Module.Dual ℝ L) × W) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (canonicalTangentMap B hn L W T hT)
    (canonicalTangentMap_bijective B hn L W T hLW hDis hT)

theorem canonicalTangentEquiv_actual (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L W T : Submodule ℝ V) (hLW : L ⊔ W = B.orthogonal L) (hDis : Disjoint L W)
    (hT : IsCompl T (B.orthogonal L)) (x : (L × Module.Dual ℝ L) × W) :
    canonicalTangentEquiv B hn L W T hLW hDis hT x =
      x.1.1.val + ((transverseDual B hn L T hT).symm x.1.2).val + x.2.val := rfl

/-- Exact signed cotangent-plus-slice symplectic formula. In convention
 i_(a,0) omega=dH_a the momentum coordinate is +alpha(a), so the cross
 term is beta(l)-alpha(k). No opposite sign is silently substituted. -/
theorem canonicalTangentEquiv_pairing (B : BilinForm ℝ V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (L W T : Submodule ℝ V) (hLW : L ⊔ W = B.orthogonal L) (hDis : Disjoint L W)
    (hT : IsCompl T (B.orthogonal L)) (hTT : T ≤ B.orthogonal T) (hTW : T ≤ B.orthogonal W)
    (x y : (L × Module.Dual ℝ L) × W) :
    B (canonicalTangentEquiv B hn L W T hLW hDis hT x)
      (canonicalTangentEquiv B hn L W T hLW hDis hT y) =
      y.1.2 x.1.1 - x.1.2 y.1.1 + B x.2.val y.2.val := by
  let P := transverseDual B hn L T hT
  let t := P.symm x.1.2
  let s := P.symm y.1.2
  have hL : L ≤ B.orthogonal L := hLW ▸ le_sup_left
  have hW : W ≤ B.orthogonal L := hLW ▸ le_sup_right
  have hll : B x.1.1.val y.1.1.val = 0 := hL y.1.1.property _ x.1.1.property
  have hlw : B x.1.1.val y.2.val = 0 := hW y.2.property _ x.1.1.property
  have hwl : B x.2.val y.1.1.val = 0 := by rw [← ha.neg_eq, hW x.2.property _ y.1.1.property,neg_zero]
  have htt : B t.val s.val = 0 := hTT s.property _ t.property
  have hwt : B x.2.val s.val = 0 := hTW s.property _ x.2.property
  have htw : B t.val y.2.val = 0 := by rw [← ha.neg_eq,hTW t.property _ y.2.property,neg_zero]
  have hls : B x.1.1.val s.val = y.1.2 x.1.1 := by
    exact (transverseDual_apply B hn L T hT s x.1.1).symm.trans
      (congrArg (fun f : Module.Dual ℝ L ↦ f x.1.1) (P.apply_symm_apply y.1.2))
  have htl : B t.val y.1.1.val = -x.1.2 y.1.1 := by
    rw [← ha.neg_eq]
    exact congrArg Neg.neg ((transverseDual_apply B hn L T hT t y.1.1).symm.trans
      (congrArg (fun f : Module.Dual ℝ L ↦ f y.1.1) (P.apply_symm_apply x.1.2)))
  change B (x.1.1.val+t.val+x.2.val) (y.1.1.val+s.val+y.2.val) = _
  simp only [map_add,LinearMap.add_apply,hll,hlw,hwl,htt,hwt,htw,hls,htl]
  ring

/-- Any invariant transverse complement paired perfectly with a
pointwise fixed orbit is itself pointwise fixed. This needs the full
operator, not a statement only about its infinitesimal derivative. -/
theorem transverse_fixed_by_symplectic_operator (B : BilinForm ℝ V) (hn : B.Nondegenerate)
    (L T : Submodule ℝ V) (hT : IsCompl T (B.orthogonal L)) (e : V ≃ₗ[ℝ] V)
    (hB : ∀ u v, B (e u) (e v) = B u v)
    (hL : ∀ l : L, e l.val = l.val) (hInv : ∀ t : T, e t.val ∈ T) (t : T) : e t.val = t.val := by
  let P := transverseDual B hn L T hT
  have ht : P ⟨e t.val,hInv t⟩ = P t := by
    ext l
    change B l.val (e t.val) = B l.val t.val
    have h := hB l.val t.val
    simpa only [hL l] using h
  exact congrArg Subtype.val (P.injective ht)
end CannasHarness.Chapter28CanonicalOrbitCotangentFiber
