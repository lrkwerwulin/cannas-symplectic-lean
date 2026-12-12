import CannasHarness.Chapter30ActualVectorMoserFixedOriginalLevel

/-! Actual native C-infinity inverse endpoint maps on the exact
same smaller open vector moment product. The genuinely complete
suspension carries the global uniqueness and moment laws. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

variable {I F Z D G : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {r δ c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y
local notation "N" => Z×VB r
local notation "S" => Z×VB c
local notation "L" => N×ℝ
local notation "W" => S×ℝ
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×Y)×ℝ)
local notation "IQ" => ModelWithCorners.prod IP IR

omit [FiniteDimensional ℝ F] [CompleteSpace F] [TopologicalSpace Z] [T2Space Z]
  [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] in
def actualNativeVectorMoserNarrowIncl (hc : c≤r) (q : S) : N :=
  (q.1,⟨q.2.1,lt_of_lt_of_le q.2.2 hc⟩)

omit [FiniteDimensional ℝ F] [CompleteSpace F] [T2Space Z] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_vector_moser_narrow_incl_smooth (hc : c≤r) :
    ContMDiff IH IH ∞ (actualNativeVectorMoserNarrowIncl (I:=I) (Z:=Z) hc) := by
  let j : VB c→VB r := fun u => ⟨u.1,lt_of_lt_of_le u.2 hc⟩
  have hj : ContMDiff IY IY ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (VB r) j).mp contMDiff_subtype_val
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst.prodMk (hj.comp contMDiff_snd)

omit [FiniteDimensional ℝ F] [CompleteSpace F] [TopologicalSpace Z] [T2Space Z]
  [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_vector_moser_narrow_incl_injective (hc : c≤r) :
    Injective (actualNativeVectorMoserNarrowIncl (I:=I) (Z:=Z) hc) := by
  intro p q hpq
  exact Prod.ext (congrArg (Prod.fst : N→Z) hpq)
    (Subtype.ext (congrArg (fun x : N => (x.2:Y)) hpq))

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

omit [T2Space Z] in
/-- Actual forward/backward evaluations from a prescribed seed
clock, restricted with the actual global moment conservation. -/
def actualNativeVectorMoserNarrowEval
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hc : c≤r) (l t : ℝ) (q : S) : S := by
  let x : L := Φ.eval ((actualNativeVectorMoserNarrowIncl hc q,l),t)
  have hx : (x.1.2:Y)=(q.2:Y) :=
    actual_native_vector_moser_complete_flow_preserves_moment h Φ
      (actualNativeVectorMoserNarrowIncl hc q,l) t
  have he : (x.1.2:Y)∈VB c := hx.symm ▸ q.2.2
  exact (x.1.1,⟨x.1.2.1,he⟩)

omit [T2Space Z] in
theorem actual_native_vector_moser_narrow_eval_incl
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hc : c≤r) (l t : ℝ) (q : S) :
    actualNativeVectorMoserNarrowIncl hc (actualNativeVectorMoserNarrowEval h Φ hc l t q)=
      (Φ.eval ((actualNativeVectorMoserNarrowIncl hc q,l),t)).1 :=
  Prod.ext rfl (Subtype.ext rfl)

omit [T2Space Z] in
theorem actual_native_vector_moser_narrow_eval_smooth
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hΦ : ContMDiff IQ IP ∞ Φ.eval) (hc : c≤r) (l t : ℝ) :
    ContMDiff IH IH ∞ (actualNativeVectorMoserNarrowEval h Φ hc l t) := by
  let Q := actualNativeVectorMoserNarrowEval h Φ hc l t
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  let f : S→L := fun q => Φ.eval ((j q,l),t)
  have hj : ContMDiff IH IH ∞ j := actual_native_vector_moser_narrow_incl_smooth hc
  have hk : ContMDiff IH IP ∞ (fun q : S => (j q,l)) := by
    have he : IP=IK := modelWithCornersSelf_prod
    rw [he]
    exact hj.prodMk contMDiff_const
  have hf : ContMDiff IH IP ∞ f := hΦ.comp (hk.prodMk contMDiff_const)
  have hpr : ContMDiff IP IH ∞ (Prod.fst : L→N) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hZ : ContMDiff IH 𝓘(ℝ,F) ∞ (Prod.fst : N→Z) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hx : ContMDiff IH IY ∞ (fun p : N => (p.2:Y)) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_subtype_val.comp contMDiff_snd
  have hR : ContMDiff IH IY ∞ (fun q : S => (Q q).2) :=
    (ContMDiff.subtypeVal_comp_iff (VB c) _).mp (hx.comp (hpr.comp hf))
  have hQ : ContMDiff IH (ModelWithCorners.prod 𝓘(ℝ,F) IY) ∞ Q :=
    (hZ.comp (hpr.comp hf)).prodMk hR
  rwa [←modelWithCornersSelf_prod] at hQ

omit [T2Space Z] in
theorem actual_native_vector_moser_narrow_eval_full_clock
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hc : c≤r) (hcδ : c≤δ/4) (l t : ℝ) (hl : l∈Ioo (-1/4:ℝ) (5/4))
    (ht : l+t∈Ioo (-1/4:ℝ) (5/4)) (q : S) :
    Φ.eval ((actualNativeVectorMoserNarrowIncl hc q,l),t)=
      (actualNativeVectorMoserNarrowIncl hc (actualNativeVectorMoserNarrowEval h Φ hc l t q),l+t) := by
  apply Prod.ext
  · exact (actual_native_vector_moser_narrow_eval_incl h Φ hc l t q).symm
  · have hq : dist (q.2:Y) 0<c := q.2.2
    rw [dist_zero_right] at hq
    exact actual_native_vector_moser_complete_flow_clock_translation h Φ
      (actualNativeVectorMoserNarrowIncl hc q,l) (hq.le.trans hcδ) hl t ht

/-- The inverse is the actual negative-time map starting at clock
one. Both directions remain in the same entire open native band. -/
def actualNativeVectorMoserNarrowDiffeomorph
    (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (hΦ : ContMDiff IQ IP ∞ Φ.eval) (hc : c≤r) (hcδ : c≤δ/4) :
    Diffeomorph IH IH S S ∞ := by
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  let f : S→S := actualNativeVectorMoserNarrowEval h Φ hc 0 1
  let g : S→S := actualNativeVectorMoserNarrowEval h Φ hc 1 (-1)
  have hF (p : S) : Φ.eval ((j p,0),1)=(j (f p),1) := by
    simpa using actual_native_vector_moser_narrow_eval_full_clock h Φ hc hcδ 0 1
      (by norm_num) (by norm_num) p
  have hG (p : S) : Φ.eval ((j p,1),-1)=(j (g p),0) := by
    simpa using actual_native_vector_moser_narrow_eval_full_clock h Φ hc hcδ 1 (-1)
      (by norm_num) (by norm_num) p
  have hgf (p : S) : g (f p)=p := by
    apply actual_native_vector_moser_narrow_incl_injective hc
    change j (g (f p))=j p
    have hgJ (q : S) : j (g q)=(Φ.eval ((j q,1),-1)).1 :=
      actual_native_vector_moser_narrow_eval_incl h Φ hc 1 (-1) q
    rw [hgJ,← hF p]
    have he := Φ.time_add (j p,0) (-1) 1
    rw [neg_add_cancel,Φ.zero] at he
    exact (congrArg Prod.fst he).symm
  have hfg (p : S) : f (g p)=p := by
    apply actual_native_vector_moser_narrow_incl_injective hc
    change j (f (g p))=j p
    have hfJ (q : S) : j (f q)=(Φ.eval ((j q,0),1)).1 :=
      actual_native_vector_moser_narrow_eval_incl h Φ hc 0 1 q
    rw [hfJ,← hG p]
    have he := Φ.time_add (j p,1) 1 (-1)
    rw [add_neg_cancel,Φ.zero] at he
    exact (congrArg Prod.fst he).symm
  exact ⟨⟨f,g,hgf,hfg⟩,actual_native_vector_moser_narrow_eval_smooth h Φ hΦ hc _ _,
    actual_native_vector_moser_narrow_eval_smooth h Φ hΦ hc _ _⟩

#print axioms actual_native_vector_moser_narrow_incl_smooth
#print axioms actual_native_vector_moser_narrow_eval_smooth
#print axioms actual_native_vector_moser_narrow_eval_full_clock
#print axioms actualNativeVectorMoserNarrowDiffeomorph
end CannasHarness.Smooth.Ch30BookCircle
