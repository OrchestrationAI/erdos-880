# Erdős Problem 880 — A Short, Lean-Verified Proof by Adding One Point to Each Interval

[C. M. Hong](https://github.com/cm-hong) · [OrchestrationAI.com](https://OrchestrationAI.com) · [ORCID](https://orcid.org/0009-0008-3012-2822)

[Paper and original Lean archive](https://doi.org/10.5281/zenodo.25678749) · [Problem 880](https://www.erdosproblems.com/880) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

## Result

For an infinite additive basis of exact order two, sums of at most two distinct terms have bounded gaps. For every order of at least three there is a basis whose restricted sums have unbounded gaps. For the explicit family at scale q ≥ 4, the cutoffs for bounded gaps and eventual coverage differ by one precisely for odd q ≥ 9.

Basis order is minimal for representations with at most h terms. The order-two lemma finds a restricted sum in every sufficiently late pair of consecutive integers. The two cutoffs apply to the specific family defined in the statement.

## Formal statements and proofs

[Challenge.lean](Challenge.lean) gives the definitions and statements. Its `sorry` placeholders are the targets for comparison. [Solution.lean](Solution.lean) contains the proofs, adapted from `Book880.lean` in the Zenodo archive by adding a module header and public imports and declarations.

[comparator.json](comparator.json) selects these declarations for checking.

- `Book880.erdos_880`
- `Book880.thresholds_all`
- `Book880.two`

## Reproduce the comparison

With Git and Elan installed, run these commands from the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake comparator
```

See [GitHub Actions](https://github.com/OrchestrationAI/erdos-880/actions) for the status of the Palomar mechanical preflight. The original audit logs are in the published archive. A successful preflight is separate from registry review and registration.

## Prior work and credits

N. Hegyvári, F. Hennecart, A. Plagne, [Answer to a question by Burr and Erdős on restricted addition, and related results](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf). The paper also cites [an earlier Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos880.lean).

C. M. Hong directed and reviewed the research. Orchestration AI, Orly AI, Anthropic and OpenAI assisted with proofs, literature searches, computation and drafting. See [formalization.yaml](formalization.yaml) for the scope and provenance of this project.

[Creative Commons Attribution 4.0 International](LICENSE)
