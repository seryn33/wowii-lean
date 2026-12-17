/-
Copyright 2026 Samuel De Queiroz (Prompt ID)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Honeycomb_reduction

/-!
# FC-3 type checks and axioms used (honeycomb arrays)

Each `audit` theorem restates a result of `Honeycomb_reduction.lean` using only the
definitions `IsHoneycomb` and `orbit` and the statement `honeycomb_array_conjecture` of
google-deepmind/formal-conjectures at commit `e7cc25ef`, and is closed by the delivered theorem.
In `audit_reduction` the left side is `type_of% @honeycomb_array_conjecture` itself, so the
kernel checks that the reduction is about the formal-conjectures statement, unchanged.
-/

public section

open Arxiv.«0911.2384»

theorem audit_tight_bound (r : ℕ) (A : Finset (Fin 3 → ℤ)) (h : IsHoneycomb r A) : r ≤ 41 :=
  FC3Honey.tight_bound h

theorem audit_finite_family : (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).Finite :=
  FC3Honey.finite_family

theorem audit_lower_bound : 12 ≤ (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).ncard :=
  FC3Honey.lower_bound

theorem audit_early_classification (r : ℕ) (A : Finset (Fin 3 → ℤ)) (h : IsHoneycomb r A)
    (hr : r ≤ 3) : ∃ i, A ∈ orbit (FC3Honey.rep i) :=
  FC3Honey.early_classification h hr

theorem audit_reduction :
    (type_of% @honeycomb_array_conjecture) ↔
      ∀ r : ℕ, 4 ≤ r → r ≤ 41 → ∀ A ∈ FC3Honey.parts r (FC3Honey.rows r), IsHoneycomb r A →
        ∃ i : Fin 12, A ∈ orbit (FC3Honey.rep i) :=
  FC3Honey.reduction

#print axioms FC3Honey.coarse_bound
#print axioms FC3Honey.radius_bound
#print axioms FC3Honey.tight_bound
#print axioms FC3Honey.finite_family
#print axioms FC3Honey.lower_bound
#print axioms FC3Honey.early_classification
#print axioms FC3Honey.reduction
#print axioms audit_tight_bound
#print axioms audit_finite_family
#print axioms audit_lower_bound
#print axioms audit_early_classification
#print axioms audit_reduction
