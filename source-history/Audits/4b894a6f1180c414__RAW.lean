import CannasHarness.Chapter06NormalQuotientEuclideanCalibration

/-! Independent audit of both literal parts of the author's HW5 #1:
the actual smooth vector bundle on TxM/TxX, its quotient projection
topology, and the Euclidean fiberwise orthogonal complement. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06NormalQuotient.RAW
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {k n : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace (Eu k) X] [IsManifold 𝓘(ℝ,Eu k) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (Eu n) Y] [IsManifold 𝓘(ℝ,Eu n) ∞ Y]
local notation "FV" => Eu k
local notation "YV" => Eu n
local notation "IX" => 𝓘(ℝ,FV)
local notation "IY" => 𝓘(ℝ,YV)
local notation "Q" => QuotientModel YV FV
abbrev RawQFiber (i : X→Y) (x : X) :=
  TangentSpace IY (i x) ⧸ (mfderiv IX IY i x).toLinearMap.range

theorem raw_actual_tangent_quotient_vector_bundle
    (i : X→Y) (hEmb : IsClosedEmbedding i)
    (hi : ContMDiff IX IY ∞ i) (hD : ∀ x, Injective (mfderiv IX IY i x)) :
    IsClosedEmbedding i ∧ Module.finrank ℝ Q=n-k ∧
      ∃ A : VectorPrebundle ℝ Q (RawQFiber (k:=k) (n:=n) i),
        letI := A.totalSpaceTopology
        letI := A.toFiberBundle
        letI := A.toVectorBundle
        ContMDiffVectorBundle ∞ Q (RawQFiber (k:=k) (n:=n) i) IX ∧
          IsQuotientMap (fun z : TotalSpace YV (i *ᵖ (TangentSpace IY : Y→Type _)) =>
            (⟨z.proj,Submodule.Quotient.mk z.snd⟩ : TotalSpace Q (RawQFiber (k:=k) (n:=n) i))) := by
  let h : NativeImmersion (F:=FV) (E:=YV) i := ⟨hi,hD⟩
  refine ⟨hEmb,?_,actualNormalPrebundle h,actualNormal_smoothVectorBundle h,
    actual_normal_quotient_projection_isQuotientMap h⟩
  simp [QuotientModel]

omit [IsManifold 𝓘(ℝ,Eu k) ∞ X] in
theorem raw_euclidean_normal_identification (i : X→Eu n) (x : X) :
    let U : Submodule ℝ YV := (mfderiv IX IY i x).toLinearMap.range
    ∃ e : (YV ⧸ U) ≃L[ℝ] Uᗮ,
      (∀ w : Uᗮ, e.symm w=Submodule.Quotient.mk w.val) ∧
      (∀ v : YV, ∃! w : Uᗮ,
        (Submodule.Quotient.mk w.val : YV ⧸ U)=Submodule.Quotient.mk v) :=
  ⟨orthogonalNormalFiberChart (F:=FV) i x,orthogonalNormalFiberChart_symm (F:=FV) i x,
    orthogonalNormalFiber_unique_representative (F:=FV) i x⟩

#print axioms raw_actual_tangent_quotient_vector_bundle
#print axioms raw_euclidean_normal_identification
end CannasHarness.Ch06NormalQuotient.RAW
