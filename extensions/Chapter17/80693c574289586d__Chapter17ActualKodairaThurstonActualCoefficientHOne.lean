import CannasHarness.Chapter17ActualKodairaThurstonSingularCoefficientWinding
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual change of coefficients on the original Kodaira–Thurston
quotient. Its existing integral chain-level identity extends over all
coefficient rings and yields both inverse maps on genuine cycles.
No universal-coefficients or flatness result is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 65000
set_option synthInstance.maxHeartbeats 20000

noncomputable section
open Set Function

namespace CannasHarness.Ch17ActualKodairaThurston

section QuotientInclusion

variable (S B C : Type*) [CommRing S] [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
variable (Z : Submodule S B) (f : C →ₗ[S] B) (hf : ∀ c, f c ∈ Z)

/-- The quotient of a submodule containing the boundaries injects into
the quotient of the full module by the same boundaries. -/
def ktCoeffQuotientInclusion :
    KTCoeffModuleQuotient S (↥Z) (f.codRestrict Z hf).range →ₗ[S]
      KTCoeffModuleQuotient S B f.range :=
  ktCoeffModuleQuotientLift S (↥Z) (f.codRestrict Z hf).range
    ((ktCoeffModuleQuotientMk S B f.range).comp Z.subtype) (by
      rintro _ ⟨c,rfl⟩
      exact ktCoeffModuleQuotientMk_of_range S B f c)

theorem ktCoeffQuotientInclusion_injective : Injective (ktCoeffQuotientInclusion S B C Z f hf) := by
  have hker (a : KTCoeffModuleQuotient S (↥Z) (f.codRestrict Z hf).range)
      (h : ktCoeffQuotientInclusion S B C Z f hf a = 0) : a = 0 := by
    obtain ⟨b,rfl⟩ := ktCoeffModuleQuotientMk_surjective S (↥Z) (f.codRestrict Z hf).range a
    change ktCoeffModuleQuotientMk S B f.range b.1 = 0 at h
    obtain ⟨c,hc⟩ := (ktCoeffModuleQuotientMk_eq_zero S B f.range b.1).mp h
    have hb : f.codRestrict Z hf c = b := Subtype.ext hc
    rw [← hb]
    exact ktCoeffModuleQuotientMk_of_range S (↥Z) (f.codRestrict Z hf) c
  intro a b hab
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hab,sub_self]

end QuotientInclusion

variable (R X : Type*) [CommRing R] [TopologicalSpace X]

abbrev KTSingularCoeffChainsModBoundaries : Type _ :=
  KTCoeffModuleQuotient R (KTSingularCoeffChain R X 1) (ktSingularCoeffDTwo R X).range

abbrev ktSingularCoeffChainClass :
    KTSingularCoeffChain R X 1 →ₗ[R] KTSingularCoeffChainsModBoundaries R X :=
  ktCoeffModuleQuotientMk R (KTSingularCoeffChain R X 1) (ktSingularCoeffDTwo R X).range

abbrev ktSingularCoeffChainClass_killsBoundary (c : KTSingularCoeffChain R X 2) :=
  @ktCoeffModuleQuotientMk_of_range R (KTSingularCoeffChain R X 1) ‹CommRing R›
    inferInstance inferInstance (KTSingularCoeffChain R X 2) inferInstance inferInstance
    (ktSingularCoeffDTwo R X) c

private theorem ktSingularCoeffBoundary_mem (c : KTSingularCoeffChain R X 2) :
    ktSingularCoeffDTwo R X c ∈ KTSingularCoeffCycles R X :=
  DFunLike.congr_fun (ktSingularCoeffDOne_comp_DTwo R X) c

abbrev ktSingularCoeffHOneForget :=
  @ktCoeffQuotientInclusion R (KTSingularCoeffChain R X 1) (KTSingularCoeffChain R X 2)
    ‹CommRing R› inferInstance inferInstance inferInstance inferInstance
    (KTSingularCoeffCycles R X) (ktSingularCoeffDTwo R X) (ktSingularCoeffBoundary_mem R X)

theorem ktSingularCoeffHOneForget_class (c : KTSingularCoeffCycles R X) :
    ktSingularCoeffHOneForget R X (ktSingularCoeffCycleClass R X c) =
      ktSingularCoeffChainClass R X c.1 := rfl

private abbrev ktCoeffCycleClass_surjective :=
  @ktCoeffModuleQuotientMk_surjective R (↥(KTSingularCoeffCycles R X)) ‹CommRing R›
    (KTSingularCoeffCycles R X).addCommGroup (KTSingularCoeffCycles R X).module
    (ktSingularCoeffBoundaryIntoCycles R X).range

abbrev ktSingularCoeffHOneForget_injective :=
  @ktCoeffQuotientInclusion_injective R (KTSingularCoeffChain R X 1) (KTSingularCoeffChain R X 2)
    ‹CommRing R› inferInstance inferInstance inferInstance inferInstance
    (KTSingularCoeffCycles R X) (ktSingularCoeffDTwo R X) (ktSingularCoeffBoundary_mem R X)

def ktSingularChainQuotientToCoeff :
    KTSingularChainsModBoundaries X →+ KTSingularCoeffChainsModBoundaries R X :=
  QuotientAddGroup.lift (ktSingularBoundaryTwo X).range
    ((ktSingularCoeffChainClass R X).toAddMonoidHom.comp (ktSingularChainToCoeff R X 1)) (by
      rintro _ ⟨c,rfl⟩
      change ktSingularCoeffChainClass R X (ktSingularChainToCoeff R X 1 (ktSingularBoundaryTwo X c)) = 0
      rw [← ktSingularCoeffDTwo_commutes_with_integral]
      exact ktSingularCoeffChainClass_killsBoundary R X (ktSingularChainToCoeff R X 2 c))

theorem ktSingularChainQuotientToCoeff_class (c : KTSingularChain X 1) :
    ktSingularChainQuotientToCoeff R X (ktSingularChainClass X c) =
      ktSingularCoeffChainClass R X (ktSingularChainToCoeff R X 1 c) := rfl

theorem ktSingularCoeffHOneForget_natural (a : KTLiteralSingularHOne X) :
    ktSingularCoeffHOneForget R X (ktSingularHOneToCoeff R X a) =
      ktSingularChainQuotientToCoeff R X (ktSingularHOneForget X a) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (ktSingularBoundaryIntoCycles X).range a
  rfl

def ktSingularCoeffConnectorChain (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    KTSingularCoeffChain R ActualKTQuotient 0 →ₗ[R] KTSingularCoeffChainsModBoundaries R ActualKTQuotient :=
  Finsupp.linearCombination R fun smp => ktSingularChainQuotientToCoeff R ActualKTQuotient
    (ktSingularConnectorChain s q (FreeAbelianGroup.of smp))

theorem ktSingularCoeffConnectorChain_natural (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (c : KTSingularChain ActualKTQuotient 0) :
    ktSingularCoeffConnectorChain R s q (ktSingularChainToCoeff R ActualKTQuotient 0 c) =
      ktSingularChainQuotientToCoeff R ActualKTQuotient (ktSingularConnectorChain s q c) := by
  have h : (ktSingularCoeffConnectorChain R s q).toAddMonoidHom.comp
      (ktSingularChainToCoeff R ActualKTQuotient 0) =
        (ktSingularChainQuotientToCoeff R ActualKTQuotient).comp (ktSingularConnectorChain s q) := by
    apply FreeAbelianGroup.lift_ext
    intro smp
    change ktSingularCoeffConnectorChain R s q
      (ktSingularChainToCoeff R ActualKTQuotient 0 (FreeAbelianGroup.of smp)) =
        ktSingularChainQuotientToCoeff R ActualKTQuotient
          (ktSingularConnectorChain s q (FreeAbelianGroup.of smp))
    rw [ktSingularChainToCoeff_of,ktSingularCoeffConnectorChain,ktSingularCoeffGen,
      Finsupp.linearCombination_single,one_smul]
  exact DFunLike.congr_fun h c

/-- The exact integral all-chain relation extends on the actual free
coefficient generators. Every extra connector chain is a function of
the actual boundary even with coefficient scalars. -/
theorem ktSingularCoeffClosure_on_every_chain (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    (ktSingularCoeffHOneForget R ActualKTQuotient).comp
      ((ktSingularFromCoeffWinding R s q).comp (ktSingularCoeffWindingOnChain R s)) =
        ktSingularCoeffChainClass R ActualKTQuotient -
          (ktSingularCoeffConnectorChain R s q).comp (ktSingularCoeffDOne R ActualKTQuotient) := by
  apply Finsupp.lhom_ext
  intro smp a
  rw [ktSingularCoeffSingle_eq_smul_gen R ActualKTQuotient smp a,map_smul,map_smul]
  congr 1
  change ktSingularCoeffHOneForget R ActualKTQuotient
      (ktSingularFromCoeffWinding R s q (ktSingularCoeffWindingOnChain R s
        (ktSingularCoeffGen R ActualKTQuotient smp))) =
    ktSingularCoeffChainClass R ActualKTQuotient (ktSingularCoeffGen R ActualKTQuotient smp) -
      ktSingularCoeffConnectorChain R s q
        (ktSingularCoeffDOne R ActualKTQuotient (ktSingularCoeffGen R ActualKTQuotient smp))
  rw [← ktSingularChainToCoeff_of,ktSingularCoeffWindingOnChain_natural,ktSingularFromCoeffWinding_natural,
    ktSingularCoeffHOneForget_natural,ktSingularCoeffDOne_commutes_with_integral,
    ktSingularCoeffConnectorChain_natural,← ktSingularChainQuotientToCoeff_class,← map_sub]
  exact congrArg (ktSingularChainQuotientToCoeff R ActualKTQuotient)
    (DFunLike.congr_fun (ktSingularWindingClosure_on_every_chain s q) (FreeAbelianGroup.of smp))

theorem ktSingularHOneCoeffWinding_right_inverse (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    RightInverse (ktSingularHOneCoeffWinding R s) (ktSingularFromCoeffWinding R s q) := by
  intro a
  obtain ⟨c,hc⟩ := ktCoeffCycleClass_surjective R ActualKTQuotient a
  change ktSingularCoeffCycleClass R ActualKTQuotient c = a at hc
  rw [← hc]
  apply ktSingularCoeffHOneForget_injective R ActualKTQuotient
  rw [ktSingularHOneCoeffWinding_class,ktSingularCoeffHOneForget_class]
  have h := DFunLike.congr_fun (ktSingularCoeffClosure_on_every_chain R s q) c.1
  change ktSingularCoeffHOneForget R ActualKTQuotient
      (ktSingularFromCoeffWinding R s q (ktSingularCoeffWindingOnChain R s c.1)) =
        ktSingularCoeffChainClass R ActualKTQuotient c.1 -
          ktSingularCoeffConnectorChain R s q
            (ktSingularCoeffDOne R ActualKTQuotient c.1) at h
  rw [show ktSingularCoeffDOne R ActualKTQuotient c.1 = 0 from c.2,map_zero,sub_zero] at h
  exact h

def ktActualCoeffHOneEquiv (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    KTLiteralCoeffHOne R ActualKTQuotient ≃ₗ[R] (Fin 3 → R) where
  toFun := ktSingularHOneCoeffWinding R s
  invFun := ktSingularFromCoeffWinding R s q
  left_inv := ktSingularHOneCoeffWinding_right_inverse R s q
  right_inv := ktSingularHOneCoeffWinding_left_inverse R s q
  map_add' := map_add _
  map_smul' := map_smul _

theorem ktActualCoeffHOne_dimension_three (K : Type*) [Field K] :
    Module.finrank K (KTLiteralCoeffHOne K ActualKTQuotient) = 3 := by
  let q := ktProjection (0 : Phase)
  exact (ktActualCoeffHOneEquiv K ktSingularCoverRepresentatives q).finrank_eq.trans
    ((Module.finrank_fintype_fun_eq_card K).trans (by decide))

theorem ktActualRealSingularBettiOne_odd :
    Odd (Module.finrank ℝ (KTLiteralCoeffHOne ℝ ActualKTQuotient)) := by
  rw [ktActualCoeffHOne_dimension_three]
  exact ⟨1,by decide⟩

#print axioms ktSingularCoeffHOneForget_natural
#print axioms ktSingularCoeffClosure_on_every_chain
#print axioms ktSingularHOneCoeffWinding_right_inverse
#print axioms ktActualCoeffHOneEquiv
#print axioms ktActualCoeffHOne_dimension_three
#print axioms ktActualRealSingularBettiOne_odd

end CannasHarness.Ch17ActualKodairaThurston
