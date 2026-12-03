.PHONY: verify demo backend
verify:
	python3 scripts/verify.py

demo:
	python3 scripts/verify.py --demo

backend:
	python3 scripts/verify.py --backend
