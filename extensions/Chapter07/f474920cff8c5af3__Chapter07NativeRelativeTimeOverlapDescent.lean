import CannasHarness.Chapter07NativeDeRhamCechCompatibility

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07NativeRelativeTimeOverlapDescent
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07ActualSmoothOverlapCorrection
open Chapter07NativeDeRhamCechCompatibility
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- The actual parameter-relative theorem: every differential identity and
exactness assumption is required ONLY for t in s. In particular s may be the
closed original Moser interval; no differential equation or smooth extension
outside that interval is silently assumed. -/
theorem exists_jointly_smooth_overlap_descent
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hCv : ∀i,Convex ℝ (U i))
    (s : Set X) (A : ι→X×E→E→L[ℝ]ℝ) (F : ι→ι→X×E→ℝ)
    (hA : ∀i,ContDiffOn ℝ ∞ (A i) (s×ˢU i))
    (hF : ∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j)))
    (hDF : ∀i j t,t∈s→∀x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (omega : X→E→E→E→ℝ)
    (hDA : ∀t∈s,∀i x,x∈U i→∀u v,
      fderiv ℝ (fun y=>A i (t,y)) x u v-
        fderiv ℝ (fun y=>A i (t,y)) x v u=omega t x u v)
    (hExact : ∀t∈s,∃L : E→E→L[ℝ]ℝ,
      DifferentiableOn ℝ L (⋃i,U i) ∧∀x∈⋃i,U i,∀u v,
      fderiv ℝ L x u v-fderiv ℝ L x v u=omega t x u v) :
    ∃G : Edge U→X×E→ℝ,
      (∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
      (∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
        HasFDerivAt (fun y=>G e (t,y)) (A e.1.2 (t,x)-A e.1.1 (t,x)) x) ∧
      ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
        G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0 := by
  classical
  let AR : ι→X×E→E→L[ℝ]ℝ := fun i p=>if p.1∈s then A i p else 0
  let FR : ι→ι→X×E→ℝ := fun i j p=>if p.1∈s then F i j p else 0
  have hAR (i : ι) : ContDiffOn ℝ ∞ (AR i) (s×ˢU i) := by
    apply (hA i).congr
    intro p hp
    simp only [AR,hp.1,if_pos]
  have hFR (i j : ι) : ContDiffOn ℝ ∞ (FR i j) (s×ˢ(U i∩U j)) := by
    apply (hF i j).congr
    intro p hp
    simp only [FR,hp.1,if_pos]
  have hDR (i j : ι) (t : X) (x : E) (hx : x∈U i∩U j) :
      HasFDerivAt (fun y=>FR i j (t,y)) (AR j (t,x)-AR i (t,x)) x := by
    by_cases ht : t∈s
    · simpa only [FR,AR,ht,if_pos] using hDF i j t ht x hx
    · simpa [FR,AR,ht] using (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x)
  have hDAR (t : X) (ht : t∈s) (i : ι) (x : E) (hx : x∈U i) (u v : E) :
      exteriorOne (fun y=>AR i (t,y)) x u v=omega t x u v := by
    simpa only [exteriorOne,AR,ht,if_pos] using hDA t ht i x hx u v
  have h := smooth_overlap_correction_of_exact_twoform U hU hCv FR AR hDR s hFR hAR
    omega hDAR hExact
  refine ⟨correctedOverlap U FR,h.1,?_,h.2⟩
  intro e t ht x hx
  simpa only [AR,ht,if_pos] using correctedOverlap_spatial_derivative U FR AR hDR t e x hx

#print axioms exists_jointly_smooth_overlap_descent
end CannasHarness.Chapter07NativeRelativeTimeOverlapDescent
