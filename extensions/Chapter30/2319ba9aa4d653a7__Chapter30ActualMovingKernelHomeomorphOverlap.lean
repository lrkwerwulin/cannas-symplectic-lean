import CannasHarness.Chapter30ActualMovingKernelChangeOperator

/-!
# Literal chart changes on the common open domain

The chart change and its inverse live on the same open overlap, and use the
kernel topologies from the two accepted fixed-fibre product charts.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (P : X → E →L[ℝ] E) (U : Set X) (a b c : X)
  {n : ℕ∞ω} (hP : ContDiffOn ℝ n P U)
  (hIdem : ∀ z ∈ U, P z * P z = P z)
  (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)

/-- A genuine transition homeomorphism on the actual open overlap. The
inverse is the same transition construction with the two centres reversed. -/
noncomputable def kernelOverlapHomeomorph :
    (kernelOverlap P U a b × (P a).ker) ≃ₜ (kernelOverlap P U a b × (P b).ker) := by
  let D := kernelOverlap P U a b
  let Fa : D × (P a).ker → D × (P b).ker := fun w =>
    (w.1, kernelChange P a b (hIdem b hb) w.1 w.2)
  let Fb : D × (P b).ker → D × (P a).ker := fun w =>
    (w.1, kernelChange P b a (hIdem a ha) w.1 w.2)
  refine ⟨⟨Fa, Fb, ?_, ?_⟩, ?_, ?_⟩
  · intro w
    refine Prod.ext rfl ?_
    exact DFunLike.congr_fun
      (kernelChange_reverse P U a b (hIdem a ha) (hIdem b hb) hIdem w.1.2) w.2
  · intro w
    refine Prod.ext rfl ?_
    exact DFunLike.congr_fun
      (kernelChange_reverse P U b a (hIdem b hb) (hIdem a ha) hIdem
        ⟨w.1.2.2,w.1.2.1⟩) w.2
  · let e : D × (P a).ker → X × (P a).ker := fun w => (w.1.1, w.2)
    have he : Continuous e :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (kernelProductChange_contDiffOn P U a b hP (hIdem b hb)).continuousOn
      |>.comp_continuous he (fun w => w.1.2)
    exact continuous_fst.prodMk h.snd
  · let e : D × (P b).ker → X × (P b).ker := fun w => (w.1.1, w.2)
    have he : Continuous e :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (kernelProductChange_contDiffOn P U b a hP (hIdem a ha)).continuousOn
      |>.comp_continuous he (fun w => ⟨w.1.2.2,w.1.2.1⟩)
    exact continuous_fst.prodMk h.snd

theorem kernelOverlapHomeomorph_apply (w : kernelOverlap P U a b × (P a).ker) :
    kernelOverlapHomeomorph P U a b hP hIdem ha hb w =
      (w.1, kernelChange P a b (hIdem b hb) w.1 w.2) := rfl

theorem kernelOverlapHomeomorph_symm_apply (w : kernelOverlap P U a b × (P b).ker) :
    (kernelOverlapHomeomorph P U a b hP hIdem ha hb).symm w =
      (w.1, kernelChange P b a (hIdem a ha) w.1 w.2) := rfl

/-- The input chart's actual image point, viewed in the other window. No
equality of putative chart changes is used to construct this point. -/
noncomputable def kernelOverlapReframe (w : kernelOverlap P U a b × (P a).ker) :
    kernelWindowTotal P U b := by
  let y := kernelChart P U a hP ha hIdem (⟨w.1.1,w.1.2.1⟩,w.2)
  exact ⟨y.1, by change w.1.1 ∈ kernelWindow P U b; exact w.1.2.2, y.2.2⟩

theorem kernelOverlap_chart_same_point (w : kernelOverlap P U a b × (P a).ker) :
    kernelChart P U b hP hb hIdem
      (⟨w.1.1,w.1.2.2⟩, (kernelOverlapHomeomorph P U a b hP hIdem ha hb w).2)
    = kernelOverlapReframe P U a b hP hIdem ha w := by
  apply Subtype.ext
  change (kernelChart P U b hP hb hIdem
    (⟨w.1.1,w.1.2.2⟩,kernelChange P a b (hIdem b hb) w.1 w.2)).1 =
      (kernelChart P U a hP ha hIdem (⟨w.1.1,w.1.2.1⟩,w.2)).1
  rw [kernelChart_apply, kernelChart_apply]
  refine Prod.ext rfl ?_
  change kernelTransport P b w.1 (kernelChange P a b (hIdem b hb) w.1 w.2 : E) =
    kernelTransport P a w.1 w.2
  rw [kernelChange_value P U a b (hIdem a ha) (hIdem b hb) hIdem w.1.2 w.2]
  exact operator_apply_inverse_apply (kernelTransport P b w.1) w.1.2.2.2
    (kernelTransport P a w.1 w.2)

/-- The proved map really is the second original chart's inverse applied to
the first original chart's image point. -/
theorem kernelOverlap_chart_inverse_formula (w : kernelOverlap P U a b × (P a).ker) :
    (kernelChart P U b hP hb hIdem).symm (kernelOverlapReframe P U a b hP hIdem ha w) =
      (⟨w.1.1,w.1.2.2⟩, (kernelOverlapHomeomorph P U a b hP hIdem ha hb w).2) := by
  rw [← kernelOverlap_chart_same_point P U a b hP hIdem ha hb w]
  exact (kernelChart P U b hP hb hIdem).symm_apply_apply _

/-- After swapping only the order of domain membership proofs, the reverse
homeomorphism evaluates to the same actual reverse overlap map. -/
theorem kernelOverlapHomeomorph_reverse_label (w : kernelOverlap P U a b × (P b).ker) :
    ((kernelOverlapHomeomorph P U a b hP hIdem ha hb).symm w).2 =
      (kernelOverlapHomeomorph P U b a hP hIdem hb ha
        (⟨w.1.1,⟨w.1.2.2,w.1.2.1⟩⟩,w.2)).2 := rfl

/-- At every point of the actual triple overlap, the transitions of the three
literal product charts satisfy their cocycle. -/
theorem kernelOverlapHomeomorph_fibre_cocycle {x : X}
    (hxa : x ∈ kernelWindow P U a) (hxb : x ∈ kernelWindow P U b)
    (hxc : x ∈ kernelWindow P U c) (v : (P a).ker) :
    (kernelOverlapHomeomorph P U b c hP hIdem hb hc
      (⟨x,⟨hxb,hxc⟩⟩,
        (kernelOverlapHomeomorph P U a b hP hIdem ha hb (⟨x,⟨hxa,hxb⟩⟩,v)).2)).2 =
      (kernelOverlapHomeomorph P U a c hP hIdem ha hc (⟨x,⟨hxa,hxc⟩⟩,v)).2 :=
  DFunLike.congr_fun
    (kernelChange_cocycle P U a b c (hIdem a ha) (hIdem b hb) (hIdem c hc)
      hIdem hxa hxb hxc) v

end Cannas.ActualMovingKernel
