import CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalMarkedSliceRank
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

section Balance

variable {D E:Type} [AddCommGroup D] [Module ℝ D]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Dimension of the actual subspace used in the slice construction,
not of a substitute model. Nondegeneracy reads the true codimension
of the orthogonal, and the given genuine direct sum reads its actual
dimension. -/
theorem actualComplementSlice_finrank_balance (O:D→ₗ[ℝ]E) (B:LinearMap.BilinForm ℝ E)
    (hB:B.Nondegenerate) (W:Submodule ℝ E)
    (hSplit:O.range⊔W=O.range.orthogonalBilin B) (hDisj:Disjoint O.range W) :
    2*finrank ℝ O.range+finrank ℝ W=finrank ℝ E := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq O.range W
  rw [hSplit,hDisj.eq_bot,finrank_bot,add_zero] at h
  let L : E→ₗ[ℝ]Module.Dual ℝ O.range := O.range.dualRestrict.comp B.flip
  have hL : Surjective L :=
    (Subspace.dualRestrict_surjective (W:=O.range)).comp (B.flip.toDual hB.flip).surjective
  have hKer : L.ker=O.range.orthogonalBilin B := by
    ext x
    change L x=0 ↔ ∀y∈O.range,B y x=0
    constructor
    · intro hx y hy
      exact DFunLike.congr_fun hx ⟨y,hy⟩
    · intro hx
      apply LinearMap.ext
      intro y
      exact hx y.val y.property
  have hD := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL,hKer,finrank_top,Subspace.dual_finrank_eq] at hD
  omega

variable [FiniteDimensional ℝ D]

/-- In the actual half-dimensional toric case the dimension is
twice the kernel of the literal original orbit derivative. This
does not yet identify that kernel with a particular stabilizer
coordinate system. -/
theorem actualComplementSlice_finrank_toric (O:D→ₗ[ℝ]E) (B:LinearMap.BilinForm ℝ E)
    (hB:B.Nondegenerate) (W:Submodule ℝ E)
    (hSplit:O.range⊔W=O.range.orthogonalBilin B) (hDisj:Disjoint O.range W)
    (hDim:finrank ℝ E=2*finrank ℝ D) :
    finrank ℝ W=2*finrank ℝ O.ker := by
  have h := actualComplementSlice_finrank_balance O B hB W hSplit hDisj
  have hK := O.finrank_range_add_finrank_ker
  omega

end Balance

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- On the very same original slice carrying the actual integer
character matrix, its true complex dimension and the number of
basis lines both equal the real dimension of the genuine original
orbit derivative kernel. Only the toric ambient dimension is added;
neither the orbit rank nor an active-weight count is supplied. -/
theorem exists_actualOriginalNativeIntegerFrame_orbitKernelRank
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    let O : Dɢ→ₗ[ℝ]E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        O.range⊔W=O.range.orthogonalBilin B ∧ Disjoint O.range W ∧ P.B=B.restrict W ∧ Finite K ∧
        (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
        (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(φ k h:ℂ) • b k) ∧
        (∀(k:K)(h:ψ.stabilizer p),φ k h=∏ i:I,(χ h i)^(A k i)) ∧
        Injective (fun (c:T)(k:K)↦ ∏ i:I,(c i)^(A k i)) ∧
        finrank ℝ W=2*finrank ℝ O.ker ∧ finrank ℂ W=finrank ℝ O.ker ∧
        Nat.card K=finrank ℝ O.ker := by
  let O : Dɢ→ₗ[ℝ]E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap
  obtain ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hφ,_hS,_hDer,hA,_hIm,hReal,hInj⟩ :=
    exists_actualOriginalNativeCharacterIntegerMatrix ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  have hAmbient : finrank ℝ Dɢ=Fintype.card N := by
    change finrank ℝ (N→EuclideanSpace ℝ (Fin 1))=_
    rw [Module.finrank_pi_fintype]
    simp
  have hW := actualComplementSlice_finrank_toric O (actualNativeOrbitBilinear Ω.form p)
    (actualNativeOrbitBilinear_nondegenerate Ω p) W hUW hD (hToric.trans (by rw [hAmbient]))
  have hC : finrank ℂ W=finrank ℝ O.ker := by omega
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  have hCard : Nat.card K=finrank ℝ O.ker :=
    Nat.card_eq_fintype_card.trans ((Module.finrank_eq_card_basis b).symm.trans hC)
  exact ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hφ,hA,hInj,hW,hC,hCard⟩

#print axioms actualComplementSlice_finrank_balance
#print axioms actualComplementSlice_finrank_toric
#print axioms exists_actualOriginalNativeIntegerFrame_orbitKernelRank
end CannasHarness.Chapter28ActualOriginalMarkedSliceRank
