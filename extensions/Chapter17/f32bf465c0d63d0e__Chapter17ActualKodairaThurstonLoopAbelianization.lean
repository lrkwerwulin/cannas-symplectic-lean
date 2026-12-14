import CannasHarness.Chapter17ActualKodairaThurstonActualFundamentalLoopGroup
import CannasHarness.Chapter17ActualKodairaThurstonAbelianization
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Module.Equiv.Basic

/-! The actual based-loop quotient's abelianization is the canonical
rank-three group detected by the non-shear deck coordinates.
Nothing about singular homology is assumed or defined here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

noncomputable section
open Function Topology
open scoped commutatorElement

namespace CannasHarness.Ch17ActualKodairaThurston

def ktActualLoopIntegralReadout {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    KTActualBasedLoopGroup q →* MultiplicativeTriple :=
  deckReadout.comp (ktActualFundamentalLoopGroupEquiv x hx).toMonoidHom

/-- This transports the old deck abelianization to the genuinely native
loop quotient, not to a proxy copy of the affine coordinate group. -/
def ktActualLoopAbelianization {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    Abelianization (KTActualBasedLoopGroup q) ≃* MultiplicativeTriple :=
  (ktActualFundamentalLoopGroupEquiv x hx).abelianizationCongr.trans
    actual_printedGamma_abelianization

theorem ktActualLoopAbelianization_of {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (a : KTActualBasedLoopGroup q) :
    ktActualLoopAbelianization x hx (Abelianization.of a) = ktActualLoopIntegralReadout x hx a := by
  change actual_printedGamma_abelianization
    (Abelianization.map (ktActualFundamentalLoopGroupEquiv x hx).toMonoidHom (Abelianization.of a)) =
    deckReadout (ktActualFundamentalLoopGroupEquiv x hx a)
  rw [Abelianization.map_of,actual_printedGamma_abelianization_apply]
  rfl

theorem ktActualLoopIntegralReadout_surjective {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) : Surjective (ktActualLoopIntegralReadout x hx) :=
  actual_printedGamma_readout_surjective.comp (ktActualFundamentalLoopGroupEquiv x hx).surjective

theorem ktActualLoopIntegralReadout_class {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) :
    ktActualLoopIntegralReadout x hx (ktActualLoopClass p) =
      deckReadout (ktBasedLoopLabel x hx p) := rfl

/-- The integral readout no longer needs a choice of initial lift:
changing the lift conjugates the label, which abelianization kills. -/
theorem ktActualLoopIntegralReadout_anchor_independent {q : ActualKTQuotient}
    (x y : Phase) (hx : ktProjection x = q) (hy : ktProjection y = q)
    (a : KTActualBasedLoopGroup q) :
    ktActualLoopIntegralReadout y hy a = ktActualLoopIntegralReadout x hx a := by
  obtain ⟨δ,rfl⟩ := (ktProjection_eq_iff_exists_smul x y).1 (hx.trans hy.symm)
  change deckReadout (ktActualFundamentalLoopGroupEquiv (δ • x) hy a) =
    deckReadout (ktActualFundamentalLoopGroupEquiv x hx a)
  rw [ktActualFundamentalLoopGroupEquiv_changeAnchor x hx δ hy,
    map_mul,map_mul,map_inv,mul_comm (deckReadout δ),mul_assoc,mul_inv_cancel,mul_one]

theorem ktActualLoopAbelianization_anchor_independent {q : ActualKTQuotient}
    (x y : Phase) (hx : ktProjection x = q) (hy : ktProjection y = q) :
    ktActualLoopAbelianization y hy = ktActualLoopAbelianization x hx := by
  apply MulEquiv.ext
  intro b
  induction b using Quotient.inductionOn with
  | _ a =>
    change ktActualLoopAbelianization y hy (Abelianization.of a) =
      ktActualLoopAbelianization x hx (Abelianization.of a)
    rw [ktActualLoopAbelianization_of,ktActualLoopAbelianization_of]
    exact ktActualLoopIntegralReadout_anchor_independent x y hx hy a

theorem ktActualLoopAbelianization_universal {A : Type*} [CommGroup A]
    {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (f : KTActualBasedLoopGroup q →* A) :
    ∃! g : MultiplicativeTriple →* A, g.comp (ktActualLoopIntegralReadout x hx) = f := by
  let e := ktActualLoopAbelianization x hx
  let g := (Abelianization.lift f).comp e.symm.toMonoidHom
  have hg : g.comp (ktActualLoopIntegralReadout x hx) = f := by
    ext a
    change Abelianization.lift f (e.symm (ktActualLoopIntegralReadout x hx a)) = f a
    rw [← ktActualLoopAbelianization_of, e.symm_apply_apply, Abelianization.lift_apply_of]
  refine ⟨g,hg,?_⟩
  intro k hk
  ext b
  obtain ⟨a,rfl⟩ := ktActualLoopIntegralReadout_surjective x hx b
  exact (DFunLike.congr_fun hk a).trans (DFunLike.congr_fun hg a).symm

/-- On actual loop classes the kernel consists of single commutators,
a concrete strengthening of the usual generated-kernel statement. -/
theorem ktActualLoopIntegralReadout_kernel {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (a : KTActualBasedLoopGroup q) :
    ktActualLoopIntegralReadout x hx a = 1 ↔ ∃ b c : KTActualBasedLoopGroup q, a = ⁅b,c⁆ := by
  let e := ktActualFundamentalLoopGroupEquiv x hx
  constructor
  · intro h
    obtain ⟨δ,κ,he⟩ := deckReadout_kernel_point_is_commutator (e a) (MonoidHom.mem_ker.mpr h)
    refine ⟨e.symm δ,e.symm κ,e.injective ?_⟩
    rw [map_commutatorElement,e.apply_symm_apply,e.apply_symm_apply]
    exact he
  · rintro ⟨b,c,rfl⟩
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

def ktActualLoopAbelianizationAddEquiv {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) : Additive (Abelianization (KTActualBasedLoopGroup q)) ≃+ Triple where
  toFun a := (ktActualLoopAbelianization x hx a.toMul).toAdd
  invFun b := Additive.ofMul ((ktActualLoopAbelianization x hx).symm (Multiplicative.ofAdd b))
  left_inv a := (ktActualLoopAbelianization x hx).symm_apply_apply a.toMul
  right_inv b := (ktActualLoopAbelianization x hx).apply_symm_apply (Multiplicative.ofAdd b)
  map_add' a b := (ktActualLoopAbelianization x hx).map_mul a.toMul b.toMul

theorem ktActualLoopAbelianization_rank_three {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) :
    Module.finrank ℤ (Additive (Abelianization (KTActualBasedLoopGroup q))) = 3 := by
  let e : Additive (Abelianization (KTActualBasedLoopGroup q)) ≃ₗ[ℤ] Triple :=
    (ktActualLoopAbelianizationAddEquiv x hx).toIntLinearEquiv
  refine e.finrank_eq.trans ?_
  change Module.finrank ℤ (ℤ × (ℤ × ℤ)) = 3
  rw [Module.finrank_prod,Module.finrank_prod]
  norm_num [CommSemiring.finrank_self]

#print axioms ktActualLoopAbelianization
#print axioms ktActualLoopAbelianization_of
#print axioms ktActualLoopIntegralReadout_anchor_independent
#print axioms ktActualLoopAbelianization_anchor_independent
#print axioms ktActualLoopAbelianization_universal
#print axioms ktActualLoopIntegralReadout_kernel
#print axioms ktActualLoopAbelianization_rank_three

end CannasHarness.Ch17ActualKodairaThurston
