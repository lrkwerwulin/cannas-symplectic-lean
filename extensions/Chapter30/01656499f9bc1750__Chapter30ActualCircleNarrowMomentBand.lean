import CannasHarness.Chapter30ActualCircleInvariantRelativeData

/-! Literal restriction to smaller original moment intervals closes
neither the time-one comparison nor a form by fiat: construct the
smooth restriction of any actual moment-preserving original tube,
and show the model coupling restricts to exactly the same formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ c : ℝ} {F E Z M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "N" => Z×nativeMomentInterval δ
local notation "S" => Z×nativeMomentInterval c

local instance (priority := 10) actualNarrowMomentChart (r : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval r) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval r)

def actualNativeMomentIntervalIncl (h : c≤δ) (t : nativeMomentInterval c) :
    nativeMomentInterval δ :=
  ⟨t.val,⟨lt_of_le_of_lt (neg_le_neg h) t.2.1,lt_of_lt_of_le t.2.2 h⟩⟩

def actualNativeCircleMomentProductIncl (h : c≤δ) (q : S) : N :=
  (q.1,actualNativeMomentIntervalIncl h q.2)

def actualNativeCircleMomentProductRestrict (q : N) (hq : |(q.2:ℝ)|<c) : S :=
  (q.1,⟨q.2.val,abs_lt.mp hq⟩)

omit [TopologicalSpace Z] in
theorem actual_native_circle_moment_product_incl_restrict (h : c≤δ)
    (q : N) (hq : |(q.2:ℝ)|<c) :
    actualNativeCircleMomentProductIncl h (actualNativeCircleMomentProductRestrict q hq : S)=q := by
  exact Prod.ext rfl (Subtype.ext rfl)

omit [TopologicalSpace Z] in
theorem actual_native_circle_moment_product_incl_injective (h : c≤δ) :
    Injective (actualNativeCircleMomentProductIncl (Z:=Z) h) := by
  intro p q hpq
  exact Prod.ext (congrArg (Prod.fst : N→Z) hpq) (Subtype.ext (congrArg (fun o : N => (o.2:ℝ)) hpq))

theorem actual_native_circle_moment_product_incl_smooth (h : c≤δ) :
    ContMDiff IH IH ∞ (actualNativeCircleMomentProductIncl (Z:=Z) h) := by
  have ht : ContMDiff IR IR ∞ (actualNativeMomentIntervalIncl h) :=
    (ContMDiff.subtypeVal_comp_iff (nativeMomentInterval δ) _).mp contMDiff_subtype_val
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst.prodMk (ht.comp contMDiff_snd)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Restrict the actual original smooth product tube onto the whole
smaller original moment band, with its exact forward formula. -/
theorem actual_native_circle_moment_tube_restrict
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (h : c≤δ)
    (e : Diffeomorph IZ IE N (nativeMomentBand μ hμ.continuous δ) ∞)
    (hM : ∀ p : N, μ (e p:M)=(p.2:ℝ)) :
    ∃ e₀ : Diffeomorph IZ IE S (nativeMomentBand μ hμ.continuous c) ∞,
      ∀ (p : S), (e₀ p:M)=(e (actualNativeCircleMomentProductIncl h p):M) := by
  let U := nativeMomentBand μ hμ.continuous δ
  let W := nativeMomentBand μ hμ.continuous c
  let j : S→N := actualNativeCircleMomentProductIncl h
  have hj : ContMDiff IZ IZ ∞ j := by
    rw [←modelWithCornersSelf_prod]; exact actual_native_circle_moment_product_incl_smooth h
  let η : W→U := fun p => ⟨p.val,⟨lt_of_le_of_lt (neg_le_neg h) p.2.1,
    lt_of_lt_of_le p.2.2 h⟩⟩
  have hη : ContMDiff IE IE ∞ η := (ContMDiff.subtypeVal_comp_iff U η).mp contMDiff_subtype_val
  let f : S→W := fun p => ⟨e (j p),by
    change μ (e (j p):M)∈Ioo (-c) c
    rw [hM]; exact p.2.2⟩
  have hf₀ : ContMDiff IZ IE ∞ (fun p : S => (e (j p):M)) :=
    (contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).comp (e.contMDiff.comp hj)
  have hf : ContMDiff IZ IE ∞ f := (ContMDiff.subtypeVal_comp_iff W f).mp hf₀
  let g₀ : W→N := e.symm ∘ η
  have hg₀ : ContMDiff IE IZ ∞ g₀ := e.symm.contMDiff.comp hη
  have hRev (p : W) : |((g₀ p).2:ℝ)|<c := by
    have hP := hM (g₀ p)
    change μ (e (e.symm (η p)):M)=((g₀ p).2:ℝ) at hP
    rw [e.apply_symm_apply] at hP
    rw [←hP]
    exact abs_lt.mpr p.2
  let g : W→S := fun p => actualNativeCircleMomentProductRestrict (g₀ p) (hRev p)
  have hg₂ : ContMDiff IE IR ∞ (fun p : W => ((g₀ p).2:ℝ)) :=
    (contMDiff_subtype_val (I:=IR) (U:=nativeMomentInterval δ) (n:=∞)).comp
      ((contMDiff_snd : ContMDiff IZ IR ∞ (Prod.snd : N→nativeMomentInterval δ)).comp hg₀)
  have hgr : ContMDiff IE IR ∞ (fun p : W => (g p).2) :=
    (ContMDiff.subtypeVal_comp_iff (nativeMomentInterval c) _).mp hg₂
  have hg : ContMDiff IE IZ ∞ g := (contMDiff_fst.comp hg₀).prodMk hgr
  have hJ (p : W) : j (g p)=g₀ p :=
    actual_native_circle_moment_product_incl_restrict h (g₀ p) (hRev p)
  have hfg (p : W) : f (g p)=p := by
    apply Subtype.ext
    change (e (j (g p)):M)=(p:M)
    rw [hJ]
    change (e (e.symm (η p)):M)=(p:M)
    rw [e.apply_symm_apply]
  have hgf (p : S) : g (f p)=p := by
    apply actual_native_circle_moment_product_incl_injective h
    change j (g (f p))=j p
    rw [hJ]
    have hηf : η (f p)=e (j p) := Subtype.ext rfl
    change e.symm (η (f p))=j p
    rw [hηf,e.symm_apply_apply]
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,fun _ => rfl⟩

variable [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F]
local instance actualNarrowMomentManifold (r : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval r) := by
  have h : IsManifold IZ ∞ (Z×nativeMomentInterval r) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- On the whole smaller product the comparison model is literally
the original coupling construction at the smaller radius; no
redefinition of its symplectic form is involved. -/
theorem actual_native_circle_coupling_restrict
    (h : c≤δ) (β : Form F Z 2) (α : Form F Z 1) (hα : α.IsSmooth) :
    (Form.pullback (actualNativeCircleMomentProductIncl (Z:=Z) h)
      (actualNativeCouplingForm (δ:=δ) β α) : Form (F×ℝ) S 2)=
      actualNativeCouplingForm (δ:=c) β α := by
  let j := actualNativeCircleMomentProductIncl (Z:=Z) h
  let r := (Prod.fst : N→Z)
  let r₀ := (Prod.fst : S→Z)
  let B : Form (F×ℝ) N 1 := Form.pullback r α
  let W : Form (F×ℝ) N 1 := fun p => (p.2:ℝ) • B p
  have hj : ContMDiff IH IH ∞ j := actual_native_circle_moment_product_incl_smooth h
  have hr : ContMDiff IH IF ∞ r := actual_native_cylinder_fst_smooth
  have hB : B.IsSmooth := Ch27NativePullback.native_pullback_smooth r hr α hα
  have hW : W.IsSmooth := actual_native_scalar_form_smooth actualNativeCylinderTime
    actual_native_cylinder_time_smooth B hB
  have hF : r ∘ j=r₀ := rfl
  have hBj : (Form.pullback j B : Form (F×ℝ) S 1)=Form.pullback r₀ α := by
    rw [show B=(Form.pullback r α : Form (F×ℝ) N 1) from rfl,
      ← actual_native_form_pullback_comp j r hj hr α,hF]
  have hWj : (Form.pullback j W : Form (F×ℝ) S 1)=
      fun p : S => (p.2:ℝ) • (Form.pullback r₀ α : Form (F×ℝ) S 1) p := by
    change Form.pullback j ((fun p : N => (p.2:ℝ) • B p) : Form (F×ℝ) N 1)=_
    rw [actual_native_form_pullback_time_weight j (fun p => (p.2:ℝ)) B,hBj]
    rfl
  change Form.pullback j (Form.pullback r β-Form.exteriorDerivative W)=_
  rw [actual_native_form_pullback_sub,← actual_native_form_pullback_comp j r hj hr β,hF,
    ← actual_native_form_exterior_pullback j hj W hW,hWj]
  rfl

#print axioms actual_native_circle_moment_product_incl_smooth
#print axioms actual_native_circle_moment_tube_restrict
#print axioms actual_native_circle_coupling_restrict
end CannasHarness.Smooth.Ch30ActualCircleCoupling
